import EFXNPlusFive.CommonInnerFrame

/-! The disputed-head board, with p's actual private label and the
three residual active atoms physically seated at the centres. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O B : I → Finset G} {C : Finset G}
  {p t m i : I} {rank : I → ℕ} {h u g z w : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem inside_contest (pose : Pose v O p t m (O m) (O m) B σ)
    (hm : Home v O t m) (bare : B p = {z}) (zC : z ∉ C)
    (hw : w ∈ O t) (hi : Home v O t i)
    (want : value v i (O i) < value v i (insert g ((O t).erase w)))
    (high : ∀ j, ¬ Home v O t j → value v j {h,g} ≤ value v j (B j))
    (mp : Home v O p m) (low : ∀ k, Home v O p k → value v k (O t) ≤ v k h)
    (priv : ∀ j, j ≠ p → v j z ≤ value v j (O j))
    (big : value v m {h,g} ≤ v m z) :
    ∃ A, Frame v C (insert w (O p)) (insert g ((O t).erase w)) h z A p m ∧
      (∀ j, ¬ Home v O t j → j ≠ p → A j = B j) ∧
      (∀ j, Other p m j → value v j (O j) ≤ value v j (A j)) := by
  obtain ⟨A,rack,left,_,gain,light⟩ := s.objection_rack pose hm bare zC hw hi want high mp low
  let S := insert w (O p)
  let D := insert g ((O t).erase w)
  have wP : w ∉ O p := fun wP => (distinct s.paid).1 (s.paid.unique p t w wP hw)
  have three : S.card = 3 := by change (insert w (O p)).card = 3; rw [card_insert_of_notMem wP,s.pair]
  have wC := (s.paid.active t (by simp)).2 hw
  have SC : S ⊆ C := insert_subset wC (s.paid.active p (by simp)).2
  have zS : z ∉ S := fun zS => zC (SC zS)
  have vp : value v p (O p) ≤ v p z := by
    simpa only [bare,value,sum_singleton] using pose.rise p
  have paidP : Pays v (fun j => v j h) D p (v p z) :=
    ⟨(s.paid.paid p h s.highest.label).trans vp,Heads.raise (s.alt_heads_p hw) vp⟩
  have paidM : Pays v (fun j => v j h) D m (v m z) :=
    ⟨(atom_le s.trial.nn m (by simp : h ∈ ({h,g} : Finset G))).trans big,
      s.alt_heads_of_room hw m (low m mp) big⟩
  let G := mountCentres A p m z S
  have frame : Frame v C S D h z G p m := rack.make_frame s.trial.nn s.highest
    three zS SC light paidP paidM (fun j j' => (priv j j'.1).trans (gain j j')) s.trial.no
  have off (j : I) (jo : Other p m j) : G j = A j :=
    (swapIn_off _ jo.2).trans (swapIn_off _ jo.1)
  refine ⟨G,frame,?_,?_⟩
  · intro j out jp
    have jm : j ≠ m := fun eq => out (eq.symm ▸ hm)
    exact (off j ⟨jp,jm⟩).trans (left j out jp)
  intro j jo
  rw [off j jo]
  exact gain j jo

end TwoLow
#print axioms TwoLow.inside_contest
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O B : I → Finset G} {C : Finset G}
  {p t m i r j : I} {rank : I → ℕ} {h u g z w b : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

/-- A genuine active-source purchase of a reserve head permits a
strict joint-selector improvement with the old t-path alternate.
No assumption on the price of M at the private-label centre. -/
theorem inside_active_block (pose : Pose v O p t m (O m) (O m) B σ)
    (hm : Home v O t m) (hw : w ∈ O t) (hb : b ∈ insert w (O p))
    (home : Home v O t i)
    (want : value v i (O i) < value v i (insert g ((O t).erase w)))
    (high : ∀ j, ¬ Home v O t j → value v j {h,g} ≤ value v j (B j))
    (low : ∀ k, Home v O p k → value v k (O t) ≤ v k h)
    (path : Walk (Away v O t B) r j) (out : ¬ Home v O t j) (rp : σ r = p)
    (buy : value v j (B j) < value v j ((insert w (O p)).erase b)) : False := by
  classical
  let K := (insert w (O p)).erase b
  let D := insert g ((O t).erase w)
  have pt := (distinct s.paid).1
  have pm := (distinct s.paid).2.1
  have tm := (distinct s.paid).2.2
  have pout : ¬ Home v O t p := fun path => pt (s.psource.no_entry path).symm
  have wP : w ∉ O p := fun wp => pt (s.paid.unique p t w wp hw)
  have wM : w ∉ O m := fun wm => tm (s.paid.unique t m w hw wm)
  have wC := (s.paid.active t (by simp)).2 hw
  have Sz : (insert w (O p)).card = 3 := by rw [card_insert_of_notMem wP,s.pair]
  have kc : K.card = 2 := by change ((insert w (O p)).erase b).card = 2; rw [card_erase_of_mem hb,Sz]
  have dcard : D.card = 3 := by
    change (insert g ((O t).erase w)).card = 3
    rw [card_insert_of_notMem (fun yes => s.spare.free t (mem_of_mem_erase yes)),
      card_erase_of_mem hw,s.triple]
  have kC : K ⊆ C := (erase_subset _ _).trans (insert_subset wC (s.paid.active p (by simp)).2)
  obtain ⟨dC,wd,dm,dp,part⟩ := s.stock_for_objection hw
  have mC := (s.paid.active m (by simp)).2
  have m2 : (O m).card = 2 := by rw [s.topPair,card_pair s.hu]
  have stock : Patch C K D (O m) := by
    refine ⟨⟨kc.ge,kC⟩,⟨by omega,dC⟩,⟨m2.ge,mC⟩,?_,?_,fun x dx mx => disjoint_left.mp dm dx mx⟩
    · intro x hx hd
      rcases mem_insert.mp (mem_of_mem_erase hx) with rfl|xp
      · exact wd hd
      exact disjoint_left.mp dp hd xp
    intro x hx xm
    rcases mem_insert.mp (mem_of_mem_erase hx) with rfl|xp
    · exact wM xm
    exact pm (s.paid.unique p m x xp xm)
  obtain ⟨W,shift⟩ := give pose.clear path out buy
  obtain ⟨τ,picked⟩ := pose.shift_left rp shift
  have mGuard : Early.Guarded v W (O m) := fun k => Heads.raise (s.paid.efx k m) (picked.rise k)
  have kGuard : Early.Guarded v W K := fun k =>
    Heads.raise (pair_guard kC kc s.paid.paid k) (picked.rise k)
  have dGuard : Early.Guarded v W D := by
    intro k
    by_cases hk : Home v O t k
    · exact Heads.raise (s.alt_heads_home hw k hk) (picked.rise k)
    by_cases kp : k = p
    · subst k
      exact Heads.raise (s.alt_heads_p hw) (picked.rise p)
    have kP : Home v O p k := by
      rcases s.origins k with l|u|m
      · exact l
      · exact (hk u).elim
      exact (hk (hm.trans m)).elim
    exact s.alt_heads_of_room hw k (low k kP) ((high k hk).trans (shift.better.rise k))
  have claimed := picked.forbid_home_current s.trial.toSelected stock kGuard dGuard mGuard i home
  rw [picked.home i home] at claimed
  exact not_lt_of_ge claimed want

end TwoLow
#print axioms TwoLow.inside_active_block
end EFXNPlusFive.CommonTopMenu
