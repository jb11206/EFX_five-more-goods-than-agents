import EFXNPlusFive.CommonMustActive
import EFXNPlusFive.CommonTopOpposite
import EFXNPlusFive.CommonTopAnchor
import EFXNPlusFive.CommonDual

/-! In the retained-M case a whole current ticket may be enlarged
exactly where it sits. The home path consumes neither that ticket
nor any exterior seat. All price checks are made at current receipts;
only the awarded home row is permitted to drop below its old price.
-/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

theorem Pose.home_chair (D : Pose v O p t m P (O m) A σ)
    (S : Setup v C rank O p t m h) (parts : Parts C J Q (O m)) (sub : P ⊆ J)
    (payJ : Early.Guarded v A J) (payQ : Early.Guarded v A Q)
    (home : Home v O t i) (high : v i h ≤ value v i Q)
    (buy : Heads v i J (value v i Q)) : False := by
  obtain ⟨τ,rt⟩ := route (show Clear (Arrow v O) from S.state.clear) home
  obtain ⟨pt,pm,tm⟩ := distinct S.state.paid
  apply S.state.no
  apply board_finish S.state.nn S.state.paid parts (τ.trans σ)
  intro j
  change Buys v J Q (O m) j (value v j (board O p t m J Q (O m) (σ (τ j))))
  by_cases ji : j = i
  · subst j
    rw [rt.endslot,D.frozen.hole,show board O p t m J Q (O m) t = Q by simp [board,pt.symm]]
    exact ⟨buy,self_heads S.state.nn i _,Heads.raise (S.M_heads i) high⟩
  have nt : τ j ≠ t := fun e => ji (τ.injective (e.trans rt.endslot.symm))
  have earn : value v j (A j) ≤ value v j (A (τ j)) := by
    by_cases eq : τ j = j
    · rw [eq]
    have h' : Home v O t j := (rt.along j eq).1
    have next : Home v O t (τ j) := h'.tail ((rt.loose j ji).resolve_left eq)
    rw [D.home _ h',D.home _ next]
    exact le_of_lt ((rt.loose j ji).resolve_left eq)
  have step : A (τ j) ⊆ board O p t m J Q (O m) (σ (τ j)) := by
    rw [← D.occupied Q nt]
    unfold board
    split
    · exact sub
    exact Subset.refl _
  exact Buys.mono (P:=J) (T:=Q) (H:=O m)
    ⟨payJ j,payQ j,S.guard_m D.rise j⟩ (earn.trans (mono_value S.state.nn j step))

/-- The inside-m branch with all original g-arm heads paid and a
real original mixed complaint in the t cone. -/
structure InsideGate (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g : G) : Prop
    extends TwoLow v C rank O p t m h u g where
  inside : Home v O t m
  mixed : ¬ HomeMixed v O p t u
  paid_g : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i)

abbrev Alt (O : I → Finset G) (t : I) (g z : G) := insert g ((O t).erase z)

namespace InsideGate
variable (S : InsideGate v C rank O p t m h u g)
include S

theorem setup : Setup v C rank O p t m h := S.inside_setup S.inside

theorem outside : ¬ Home v O t p := fun tp =>
  (distinct S.paid).1.symm (S.psource.no_entry tp)

theorem origin (off : ¬ Home v O t i) : Home v O p i :=
  (S.origins i).resolve_right (fun h' => h'.elim off (fun mi => off (S.inside.trans mi)))

theorem pc (ha : a ∈ O p) : a ∈ C := (S.paid.active p (by simp)).2 ha
theorem tc (hz : z ∈ O t) : z ∈ C := (S.paid.active t (by simp)).2 hz
theorem uc : u ∈ C := (S.paid.active m (by simp)).2 S.toTwoLow.at_u
theorem distinct_pt (ha : a ∈ O p) (hz : z ∈ O t) : a ≠ z :=
  fun e => (distinct S.paid).1 (S.paid.unique p t z (e ▸ ha) hz)
theorem distinct_pu (ha : a ∈ O p) : a ≠ u :=
  fun e => (distinct S.paid).2.1 (S.paid.unique p m u (e ▸ ha) S.toTwoLow.at_u)
theorem distinct_tg (hz : z ∈ O t) : z ≠ g :=
  fun e => S.toTwoLow.spare.free t (e ▸ hz)

theorem parts (hz : z ∈ O t) :
    Parts C (Alt O t g z) (insert z (O p)) (O m) := by
  have nz : z ∉ O m := fun e => (distinct S.paid).2.2 (S.paid.unique _ _ _ hz e)
  exact ((S.alternate_parts hz).back nz).reverse

theorem alt_three (hz : z ∈ O t) : (Alt O t g z).card = 3 := by
  rw [Alt,card_insert_of_notMem (show g ∉ (O t).erase z from
    fun e => S.toTwoLow.spare.free t (mem_erase.mp e).2),card_erase_of_mem hz,S.triple]

theorem alt_heads (hz : z ∈ O t) : Early.Guarded v O (Alt O t g z) :=
  S.alternate_guard S.paid_g hz

theorem alt_home (hz : z ∈ O t) : HomeGuard v O t (Alt O t g z) :=
  S.alternate_shut S.paid_g hz

theorem place (hz : z ∈ O t) (bid : value v i (O i) < value v i (Alt O t g z)) :
    ∃ A σ, Pose v O p t m (Alt O t g z) (O m) A σ := by
  have away : ¬ Home v O t i := fun ti => (S.alt_home hz i ti).not_gt bid
  obtain ⟨A,act⟩ := give S.original.clear (old_path (S.origin away) away) away bid
  exact ⟨A,S.original.shift_left rfl act⟩

theorem t_arm (hz : z ∈ O t) (ha : a ∈ O p)
    (D : Pose v O p t m (Alt O t g z) (O m) A σ) : HomeGuard v O t {a,z} := by
  have sub : ({a,z} : Finset G) ⊆ insert z (O p) :=
    insert_subset (mem_insert_of_mem ha) (singleton_subset_iff.mpr (mem_insert_self _ _))
  have patch := (S.parts hz).into (by rw [S.alt_three hz];decide)
    (card_pair (S.distinct_pt ha hz)).ge S.setup.two.ge sub
  intro k tk
  rw [← D.home k tk]
  exact D.forbid_home_current S.trial.toSelected patch (guard_up (S.alt_heads hz) D.rise)
    (guard_up (S.pair_guarded (S.pc ha) (S.tc hz)) D.rise) (S.setup.guard_m D.rise) k tk

theorem opposite_arm (hz : z ∈ O t) (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (want : Wants v O t {a,g}) (D : Pose v O p t m (Alt O t g z) (O m) A σ) :
    Whole v O {b,z} := by
  obtain ⟨j,tj,bid⟩ := want
  intro i
  by_cases ti : Home v O t i
  · exact S.t_arm hz hb D i ti
  exact le_of_not_gt (fun req =>
    S.trial.no_crossed_arms (by simp) (by simp) (distinct S.paid).1 hb ha ab.symm hz
      S.toTwoLow.spare.mem (Or.inr S.toTwoLow.spare.free) (S.distinct_tg hz)
      (S.origin ti) tj ti req bid.le)

end InsideGate
#print axioms Pose.home_chair
#print axioms InsideGate.opposite_arm
end
end EFXNPlusFive.CommonTopMenu
