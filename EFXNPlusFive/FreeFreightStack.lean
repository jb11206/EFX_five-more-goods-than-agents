import EFXNPlusFive.FreePartition

/-!
# Assembly at a fixed inner vacancy

A reserved pair Q and exterior packet J leave precisely one unassigned
packet K. Use a common construction both for K a quartet and for K, J
two triples; every physical label is counted before the price argument.
-/
namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [Fintype G] [DecidableEq I]
    {X : Finset I} {T S Q C D J K : Finset G} {p t r : I}
    {V H R A : I → Finset G} {v : I → G → ℝ}

structure Stack (C Q J K : Finset G) (p r t : I) (A : I → Finset G) : Prop
    extends Active C {p,r,t} A where
  pr : p ≠ r
  pt : p ≠ t
  rt : r ≠ t
  inner : A p = Q
  outer : A r = J
  unfilled : A t = K

theorem Rack.stack (x : Rack X T Q t p V) (a : Freight X S J R)
    (u : Partition C S T) (hQ : Q ⊆ C) (hJ : J ⊆ C) (hK : K ⊆ C)
    (hQJ : Disjoint Q J) (hQK : Disjoint Q K) (hJK : Disjoint J K)
    (hsum : Q.card + J.card + K.card = C.card) :
    ∃ r ∉ X, Stack C Q J K p r t (combine X t V R K) := by
  obtain ⟨r,hr,he,hb⟩ := a.owner
  have hmem : Q ∪ J ∪ K = C := by
    apply eq_of_subset_of_card_le (union_subset (union_subset hQ hJ) hK)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hQK,hJK⟩),
      card_union_of_disjoint hQJ,hsum]
  have hsep : Disjoint K (T ∪ Q ∪ (S ∪ J)) := by
    have sepT : Disjoint T K := disjoint_left.mpr fun _ ht hk => u.right ht (hK hk)
    have sepS : Disjoint S K := disjoint_left.mpr fun _ hs hk => u.left hs (hK hk)
    exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨sepT.symm,hQK.symm⟩,
      disjoint_union_right.mpr ⟨sepS.symm,hJK.symm⟩⟩
  obtain ⟨cover,uniq⟩ := x.merge a.cover a.unique (u.separate hQ hJ hQJ) hsep
  have hpr : p ≠ r := fun h => hr (h ▸ mem_of_mem_erase x.active)
  have hpt := (mem_erase.mp x.active).1
  have hrt : r ≠ t := fun h => hr (h.symm ▸ x.hole)
  let B := combine X t V R K
  have bp : B p = Q := (combine_in x.active).trans x.pair
  have br : B r = J := (combine_out x.hole hr).trans he
  have bt : B t = K := combine_on
  refine ⟨r,hr,⟨card_eq_three.mpr ⟨p,r,t,hpr,hpt,hrt,rfl⟩,?_,?_,?_,uniq⟩,
    hpr,hpt,hrt,bp,br,bt⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    change B i ⊆ C
    rcases hi with h | h | h
    · rwa [h,bp]
    · rwa [h,br]
    rwa [h,bt]
  · intro i hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    by_cases hix : i ∈ X
    · have hm := mem_erase.mpr ⟨hi.2.2,hix⟩
      obtain ⟨g,hg,e⟩ := x.bare _ hm hi.1
      exact ⟨g,u.right hg,(combine_in hm).trans e⟩
    obtain ⟨g,hg,e⟩ := hb _ hix hi.2.1
    exact ⟨g,u.left hg,(combine_out x.hole hix).trans e⟩
  · intro g
    apply (cover _).mp
    by_cases hg : g ∈ C
    · rw [← hmem] at hg
      simp only [mem_union] at hg ⊢
      tauto
    have hh : g ∈ S ∪ T := by rw [u.union]; exact mem_sdiff.mpr ⟨mem_univ _,hg⟩
    simp only [mem_union] at hh ⊢
    tauto

omit [Fintype G] [DecidableEq G] in
theorem Stack.double (a : Stack C Q J K p r t A)
    (hQ : Q.card = 2) (hJ : J.card = 3) (hK : K.card = 3) :
    Double C t r {p,r,t} A := by
  refine ⟨a.toActive,a.rt.symm,⟨by simp,by rw [a.unfilled,hK]⟩,
    ⟨by simp,by rw [a.outer,hJ]⟩,?_⟩
  intro i hi hit hir
  have hip : i = p := by simpa [hit,hir] using hi
  rw [hip,a.inner,hQ]

omit [Fintype G] [DecidableEq G] in
theorem Stack.quartet (a : Stack C Q J K p r t A)
    (hQ : Q.card = 2) (hJ : J.card = 2) (hK : K.card = 4) :
    Inventory C t {p,r} A := by
  refine ⟨card_pair a.pr,by simp [a.pt.symm,a.rt.symm],
    ⟨by rw [a.unfilled,hK],a.inside _ (by simp)⟩,?_,?_,a.cover,a.unique⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with h | h
    · exact ⟨by rw [h,a.inner,hQ],a.inside _ (by simp [h])⟩
    exact ⟨by rw [h,a.outer,hJ],a.inside _ (by simp [h])⟩
  intro i hit hi
  exact a.bare _ (by simpa [hit] using hi)

omit [Fintype G] in
theorem Rack.pay (x : Rack X T Q t p V) (pay : I → Finset G → Prop)
    (inner : ∀ i ∈ X.erase t, pay i (V i)) (outer : ∀ i ∉ X, pay i (R i)) :
    ∀ i, i ≠ t → pay i (combine X t V R K i) := by
  intro i hi
  by_cases hix : i ∈ X
  · have hm := mem_erase.mpr ⟨hi,hix⟩
    rw [combine_in hm]
    exact inner _ hm
  rw [combine_out x.hole hix]
  exact outer _ hix

#print axioms Rack.stack
#print axioms Stack.double
#print axioms Stack.quartet
end EFXNPlusFive.FreeHole
