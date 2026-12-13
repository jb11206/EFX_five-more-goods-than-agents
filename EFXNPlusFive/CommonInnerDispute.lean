import EFXNPlusFive.CommonInnerWinner

/-! Original R objections to a proper head of T+g. Its t path cannot
meet m after the reverse T bound. A missed pair head forces a real
left buyer, and the disjoint old return rules out both crossed
P-arm plus omitted-atom pairs on R. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G} {p t m i : I}
  {rank : I → ℕ} {h u g z : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem home_alternate_objection (hz : z ∈ O t)
    (hi : Home v O t i)
    (want : value v i (O i) < value v i (insert g ((O t).erase z)))
    (mp : Home v O p m) (low : ∀ k, Home v O p k → value v k (O t) ≤ v k h) :
    ¬ Home v O m i ∧
      (∃ x ∈ (O t).erase z, ∃ j, Home v O p j ∧ ¬ Home v O t j ∧
        value v j (O j) < value v j {x,g}) ∧
      ∀ k, Home v O t k → ∀ c ∈ O p, value v k {c,z} ≤ value v k (O k) := by
  have ng : g ∉ (O t).erase z := fun hg => s.spare.free t (mem_erase.mp hg).2
  have sz : ((O t).erase z).card = 2 := by rw [card_erase_of_mem hz,s.triple]
  have mout : ¬ Home v O m i := by
    intro mi
    have below : value v i ((O t).erase z) ≤ v i h :=
      (mono_value s.trial.nn _ (erase_subset _ _)).trans (low i (mp.trans mi))
    have against : value v i (insert g ((O t).erase z)) ≤ value v i {h,g} := by
      rw [value, sum_insert ng]
      have hEq : value v i ({h,g} : Finset G) = v i g + v i h := by
        rw [pair_comm h g,value,sum_insert (by simp [s.hg.symm]),sum_singleton]
      rw [hEq]
      exact add_le_add (le_refl _) below
    exact (not_lt_of_ge (s.shut_m i mi)) (want.trans_le against)
  have someHead : ∃ x ∈ (O t).erase z, ∃ j, value v j (O j) < value v j {x,g} := by
    by_contra! none
    have guard : Early.Guarded v O (insert g ((O t).erase z)) :=
      fun i => pad_heads s.trial.nn sz (s.paid.efx i t z hz) (fun x hx => none x hx i)
    have card : 2 ≤ (insert g ((O t).erase z)).card := by
      rw [card_insert_of_notMem ng,sz]; decide
    exact (not_lt_of_ge (s.trial.no_local (r:=t) (by simp) s.spare.mem s.spare.free
      (insert_subset_insert g (erase_subset _ _)) card guard hi)) want
  obtain ⟨x,hx,j,buy⟩ := someHead
  have xt := mem_of_mem_erase hx
  obtain ⟨jp,jout,_,_⟩ := s.pair_location xt buy
  refine ⟨mout,⟨x,hx,j,jp,jout,buy⟩,?_⟩
  intro k tk c cp
  apply le_of_not_gt
  intro expensive
  have xz : x ≠ z := (mem_erase.mp hx).1
  have xg : x ≠ g := fun eq => s.spare.free t (eq ▸ xt)
  have cz : c ≠ z := fun eq => (distinct s.paid).1 (s.paid.unique p t c cp (eq.symm ▸ hz))
  have cx : c ≠ x := fun eq => (distinct s.paid).1 (s.paid.unique p t c cp (eq.symm ▸ xt))
  have gz : g ≠ z := fun eq => s.spare.free t (eq.symm ▸ hz)
  have gc : g ≠ c := fun eq => s.spare.free p (eq.symm ▸ cp)
  have xC := (s.paid.active t (by simp)).2 xt
  have cC := (s.paid.active p (by simp)).2 cp
  have zC := (s.paid.active t (by simp)).2 hz
  have xSet : ({x,g} : Finset G) ⊆ C := by simp [insert_subset,xC,s.spare.mem]
  have zSet : ({c,z} : Finset G) ⊆ C := by simp [insert_subset,cC,zC]
  have dis : Disjoint ({x,g} : Finset G) {c,z} := by
    apply disjoint_left.mpr
    intro y h1 h2
    simp only [mem_insert,mem_singleton] at h1 h2
    rcases h1 with rfl|rfl <;> rcases h2 with e|e
    · exact cx e.symm
    · exact xz e
    · exact gc e
    exact gz e
  apply s.trial.no_dual (r:=p) (t:=t) (by simp) (by simp) (distinct s.paid).1 xSet zSet
    (card_pair xg).ge (card_pair cz).ge dis ?_
    (pair_guard xSet (card_pair xg) s.paid.paid)
    (pair_guard zSet (card_pair cz) s.paid.paid)
    jp tk jout buy expensive.le
  intro y hy
  simp only [mem_union,mem_insert,mem_singleton] at hy
  rcases hy with (rfl|rfl)|rfl|rfl
  · exact Or.inr (Or.inl xt)
  · exact Or.inr (Or.inr s.spare.free)
  · exact Or.inl cp
  exact Or.inr (Or.inl hz)

end TwoLow
#print axioms TwoLow.home_alternate_objection
end EFXNPlusFive.CommonTopMenu
