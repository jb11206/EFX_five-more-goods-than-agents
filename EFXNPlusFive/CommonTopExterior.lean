import EFXNPlusFive.CommonTopEconomy
import EFXNPlusFive.CommonCap

/-! [1258] The exterior claimant is financed by the real p path while m takes the better of an extension of T and h+g. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B N : I → Finset G} {Q J Y : Finset G} {q y w c d l : G} {s : I}
variable {d₀ d₁ : I} {X : Finset I}

open EFXNPlusFive.CommonReach
variable {R U V W : Finset G}

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem E_parts : Parts C (insert u (O p)) (O t) {h,g} := by
  have ug : u ≠ g := fun e => L.spare.free m (e ▸ L.at_u)
  have small : Parts (insert g (O m)) {u} ∅ {h,g} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro z; rw [L.topPair]; simp only [mem_insert,mem_singleton,notMem_empty,false_or,
        or_left_comm,or_comm]
    · intro z _; simp
    · intro z hz; rw [mem_singleton.mp hz]; simp [L.hu.symm,ug]
    · intro z hz; simp at hz
  simpa only [union_comm (O p) {u},singleton_union,union_empty] using parts_of_old L.paid L.spare small

theorem exterior_path (off : ¬ Home v O t i) : Home v O p i :=
  (L.origins i).resolve_right (fun h' => h'.elim off (fun mi => off (L.inside.trans mi)))

theorem right_menu (off : ¬ Home v O t i)
    (bid : value v i (O i) < value v i P) (sub : O t ⊆ Q) :
    ∃ ρ : Equiv.Perm I, ρ i = p ∧
      value v m (board O p t m P Q {h,g} (ρ m)) = max (value v m Q) (value v m {h,g}) ∧
      ∀ r, r ≠ m →
        (r ≠ p ∧ value v r (O r) ≤ value v r (board O p t m P Q {h,g} (ρ r))) ∨
          value v r (O r) < value v r (board O p t m P Q {h,g} (ρ r)) := by
  have im : ¬ Home v O m i := fun mi => off (L.inside.trans mi)
  have path := L.exterior_path off
  obtain ⟨pt,pm,tm⟩ := distinct L.paid
  have tt : Home v O t t := .refl
  have mt : ¬ Home v O m t := fun mt => tm.symm (L.tsource.no_entry mt)
  let W := board O p t m P Q {h,g}
  have wi : W p = P := by simp [W,board]
  have wt : W t = Q := by simp [W,board,pt.symm]
  have wm : W m = {h,g} := by simp [W,board,pm.symm,tm.symm]
  have gain {ρ : Equiv.Perm I} {r : I} (np : ρ r ≠ p) (nt : ρ r ≠ t)
      (nm : ρ r ≠ m) (move : ρ r = r ∨ Arrow v O r (ρ r)) :
      (r ≠ p ∧ value v r (O r) ≤ value v r (W (ρ r))) ∨ value v r (O r) < value v r (W (ρ r)) := by
    rw [show W (ρ r) = O (ρ r) by simp [W,board,np,nt,nm]]
    rcases move with eq|edge
    · exact .inl ⟨fun e => np (eq.trans e),by rw [eq]⟩
    exact .inr edge
  rcases le_total (value v m Q) (value v m {h,g}) with small|big
  · obtain ⟨ρ,pi,tt',mm,more⟩ := two_turns L.trial.clear path tt off im mt
    refine ⟨ρ,pi,?_,?_⟩
    · rw [mm,show board O p t m P Q {h,g} m = {h,g} from wm,max_eq_right small]
    intro r rm
    by_cases ri : r = i
    · right;rw [ri,pi,show board O p t m P Q {h,g} p = P from wi];exact bid
    by_cases rt : r = t
    · left;rw [rt,tt',show board O p t m P Q {h,g} t = Q from wt]
      exact ⟨pt.symm,mono_value L.trial.nn _ sub⟩
    exact gain (ρ := ρ) (fun e => ri (ρ.injective (e.trans pi.symm)))
      (fun e => rt (ρ.injective (e.trans tt'.symm)))
      (fun e => rm (ρ.injective (e.trans mm.symm))) (more _ ri rt)
  obtain ⟨j,tj,want⟩ := L.buyer
  have mj : ¬ Home v O m j := fun mj => (L.shut_m j mj).not_gt want
  obtain ⟨ρ,pi,tj',mm,more⟩ := two_turns L.trial.clear path tj off im mj
  let ρ' := ρ.trans (Equiv.swap t m)
  have pi' : ρ' i = p := by simp [ρ',pi,Equiv.swap_apply_of_ne_of_ne pt pm]
  have jm : ρ' j = m := by simp [ρ',tj']
  have tm' : ρ' m = t := by simp [ρ',mm]
  refine ⟨ρ',pi',?_,?_⟩
  · rw [tm',show board O p t m P Q {h,g} t = Q from wt,max_eq_left big]
  intro r rm
  by_cases ri : r = i
  · right;rw [ri,pi',show board O p t m P Q {h,g} p = P from wi];exact bid
  by_cases rj : r = j
  · right;rw [rj,jm,show board O p t m P Q {h,g} m = {h,g} from wm];exact want
  have nt : ρ r ≠ t := fun e => rj (ρ.injective (e.trans tj'.symm))
  have nm : ρ r ≠ m := fun e => rm (ρ.injective (e.trans mm.symm))
  rw [show ρ' r = ρ r from Equiv.swap_apply_of_ne_of_ne nt nm]
  exact gain (ρ := ρ) (fun e => ri (ρ.injective (e.trans pi.symm))) nt nm (more _ ri rj)

theorem exterior_priority (ha : a ∈ O p) (off : ¬ Home v O t i)
    (bid : value v i (O i) < value v i {a,u}) : rank m < rank p := by
  have au : a ≠ u := fun eq => (distinct L.paid).2.1 (L.paid.unique _ _ _ ha (eq ▸ L.at_u))
  have ac := (L.paid.active p (by simp)).2 ha
  have uc := (L.paid.active m (by simp)).2 L.at_u
  have sub : ({a,u} : Finset G) ⊆ insert u (O p) :=
    insert_subset (mem_insert_of_mem ha) (singleton_subset_iff.mpr (by simp))
  have patch := (L.E_parts.swap.into (by rw [L.triple];decide) (card_pair au).ge
    (card_pair L.hg).ge sub).swap
  obtain ⟨ρ,_,top,rise⟩ := L.right_menu off bid (Subset.refl _)
  let Y := fun j => board O p t m {a,u} (O t) {h,g} (ρ j)
  have up (j) (jm : j ≠ m) : value v j (O j) ≤ value v j (Y j) :=
    (rise _ jm).elim (fun e => e.2) (fun e => e.le)
  have legal : Joint v C Y := by
    apply patch.paid_board L.trial.nn L.paid L.highest ρ
    intro j
    change v j h ≤ value v j (Y j) ∧ Buys v {a,u} (O t) {h,g} j (value v j (Y j))
    have bills : v j h ≤ value v j (Y j) ∧ Heads v j (O t) (value v j (Y j)) := by
      by_cases jm : j = m
      · subst j
        unfold Y
        rw [top]
        exact ⟨(atom_le L.trial.nn _ (show h ∈ ({h,g} : Finset G) by simp)).trans
          (le_max_right ..),covered L.trial.nn (le_max_left ..)⟩
      exact ⟨(L.paid.paid j _ L.h_core).trans (up j jm),
        Heads.raise (L.paid.efx j t) (up j jm)⟩
    exact ⟨bills.1,Heads.raise (L.at_high ac uc j) bills.1,bills.2,
      Heads.raise (L.at_high L.h_core L.spare.mem j) bills.1⟩
  have gain := (rise p (distinct L.paid).2.1).resolve_left (fun e => e.1 rfl)
  obtain ⟨j,earlier,loss⟩ := L.trial.best Y legal p gain
  have jm : j = m := by_contra (fun ne => (up j ne).not_gt loss)
  exact jm ▸ earlier

theorem exterior_parts (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b) :
    Parts C {a,u} (insert b (O t)) {h,g} := by
  have pp : O p = {a,b} := by
    exact (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [L.pair,card_pair ab])).symm
  have bu : b ≠ u := fun eq => (distinct L.paid).2.1 (L.paid.unique _ _ _ hb (eq ▸ L.at_u))
  have S := L.E_parts.swap
  rw [pp,show (insert u {a,b} : Finset G) = insert b {a,u} by
    ext x;simp only [mem_insert,mem_singleton];tauto] at S
  exact S.back (by simp [ab.symm,bu])

theorem exterior_head (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (off : ¬ Home v O t i) (bid : value v i (O i) < value v i {a,u}) :
    ¬ Early.Guarded v O (insert b (O t)) := by
  intro guard
  have ac := (L.paid.active p (by simp)).2 ha
  have uc := (L.paid.active m (by simp)).2 L.at_u
  obtain ⟨ρ,_,top,rise⟩ := L.right_menu off bid (subset_insert b (O t))
  apply L.trial.no
  apply board_finish L.trial.nn L.paid (L.exterior_parts ha hb ab) ρ
  intro j
  by_cases jm : j = m
  · subst j;rw [top]
    have high := (atom_le L.trial.nn m (show h ∈ ({h,g} : Finset G) by simp)).trans
      (le_max_right (value v m (insert b (O t))) _)
    exact ⟨Heads.raise (L.at_high ac uc m) high,covered L.trial.nn (le_max_left ..),
      covered L.trial.nn (le_max_right ..)⟩
  exact Buys.mono (show Buys v {a,u} (insert b (O t)) {h,g} j (value v j (O j)) from
    ⟨L.pair_guarded ac uc j,guard j,L.pair_guarded L.h_core L.spare.mem j⟩)
      ((rise _ jm).elim (fun e => e.2) (fun e => e.le))

theorem p_order (paid_g : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (ha : a ∈ O p) (off : ¬ Home v O t i) (bid : value v i (O i) < value v i {a,u})
    (hz : z ∈ O t) (he : x ∈ O p) : value v p (Alt O t g z) ≤ value v p {h,x} := by
  have cap := L.paid.paid t _ L.h_core
  exact L.alternate_cap paid_g (fun _ he =>
    (L.arm_low paid_g (.refl : Home v O t t) cap he).le.trans cap)
    (.inl (L.exterior_priority ha off bid)) hz he

end TwoLow

#print axioms TwoLow.right_menu
#print axioms TwoLow.exterior_priority
#print axioms TwoLow.exterior_head
#print axioms TwoLow.p_order

end
end EFXNPlusFive.CommonTopMenu
