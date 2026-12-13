import EFXNPlusFive.PacketExterior

/-!
# The ordinary packet inventory of a closed side

The unreached side contains its actual pure neighbourhood and at most two
physical pairs. Rematching the other side releases an additional pair.
-/

namespace EFXNPlusFive.VacantMenu

open Finset Matching TwoTops PaidFour

variable {I G : Type*} [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C W : Finset G} {s e : I} {B : I → Finset G}
  {X Z D : Finset I} {f : I → G}

/-- Indices of the occupied singletons on the indicated side. -/
def singles (B : I → Finset G) (s : I) (X : Finset I) : Finset I :=
  (X.erase s).filter fun i => (B i).card = 1

/-- Indices of the other occupied packets on that side. -/
def doubles (B : I → Finset G) (s : I) (X : Finset I) : Finset I :=
  (X.erase s) \ singles B s X

omit [DecidableEq G] in
theorem singles_sub (B : I → Finset G) (s : I) (X : Finset I) :
    singles B s X ⊆ X.erase s := filter_subset _ _

omit [DecidableEq G] in
theorem doubles_sub (B : I → Finset G) (s : I) (X : Finset I) :
    doubles B s X ⊆ X.erase s := sdiff_subset

omit [DecidableEq G] in
theorem split_card (B : I → Finset G) (hs : s ∈ X) :
    (doubles B s X).card + (singles B s X).card + 1 = X.card := by
  rw [doubles,card_sdiff_add_card_eq_card (singles_sub B s X),card_erase_add_one hs]

theorem single_shape (a : VacantMenu v C s B) {i : I} (hi : i ∈ singles B s X) :
    ∃ x, x ∉ C ∧ B i = {x} := by
  obtain ⟨hie,h1⟩ := mem_filter.mp hi
  rcases a.ordinary i (mem_erase.mp hie).1 with ⟨h2,_⟩ | h
  · omega
  exact h

theorem double_shape (a : VacantMenu v C s B) {i : I} (hi : i ∈ doubles B s X) :
    (B i).card = 2 ∧ B i ⊆ C := by
  obtain ⟨hie,hno⟩ := mem_sdiff.mp hi
  rcases a.ordinary i (mem_erase.mp hie).1 with h | ⟨x,_,hx⟩
  · exact h
  exact (hno (mem_filter.mpr ⟨hie,by rw [hx,card_singleton]⟩)).elim

theorem double_mem (a : VacantMenu v C s B) {i : I} {x : G} (hi : i ∈ X.erase s)
    (hx : x ∈ C) (hxi : x ∈ B i) : i ∈ doubles B s X := by
  refine mem_sdiff.mpr ⟨hi,?_⟩
  intro h
  obtain ⟨y,hy,hb⟩ := a.single_shape h
  rw [hb,mem_singleton] at hxi
  exact hy (hxi ▸ hx)

omit [DecidableEq I] in
theorem disjoint_index (a : VacantMenu v C s B) (X : Finset I) :
    (↑X : Set I).PairwiseDisjoint B := by
  intro i _ j _ hij
  exact disjoint_left.mpr fun {g} hi hj => hij (a.unique i j g hi hj)

theorem double_card (a : VacantMenu v C s B) (X : Finset I) :
    ((doubles B s X).biUnion B).card = 2 * (doubles B s X).card := by
  rw [card_biUnion (a.disjoint_index _),
    sum_eq_card_nsmul (b := 2) (fun _ h => (a.double_shape h).1)]
  simp [Nat.mul_comm]

theorem double_sub_C (a : VacantMenu v C s B) (X : Finset I) :
    (doubles B s X).biUnion B ⊆ C :=
  biUnion_subset_iff_forall_subset.mpr fun _ hi => (a.double_shape hi).2

section Pure

variable [Fintype G]

theorem single_seats (a : VacantMenu v C s B) (X : Finset I) :
    Seats (eligible v C) (singles B s X) ((singles B s X).biUnion B) := by
  let L := singles B s X
  have hs (i : ↥L) := a.single_shape i.2
  let g : ↥L → G := fun i => (hs i).choose
  have hg (i : ↥L) : g i ∉ C ∧ B i.1 = {g i} := (hs i).choose_spec
  have hw (i : ↥L) : g i ∈ B i.1 := by rw [(hg i).2]; exact mem_singleton_self _
  refine ⟨g,?_,?_,?_⟩
  · intro i j hij
    exact Subtype.ext (a.unique i.1 j.1 _ (hw i) (hij.symm ▸ hw j))
  · intro i
    have hn := (mem_erase.mp (singles_sub B s X i.2)).1
    refine mem_eligible.mpr ⟨(hg i).1,fun t ht => ?_⟩
    simpa only [(hg i).2,value,sum_singleton] using a.paid i.1 hn t ht
  · ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨i.1,i.2,hw i⟩
    · intro hx
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
      let j : ↥L := ⟨i,hi⟩
      have hj : x ∈ B j.1 := hxi
      rw [(hg j).2,mem_singleton] at hj
      exact mem_image.mpr ⟨j,mem_attach _ _,hj.symm⟩

variable [Fintype I]

omit [Fintype G] in
/-- Any packet containing a sufficiently dear atom is itself sufficiently
dear. This includes the missing mixed pair in the bare-release case. -/
theorem ClosedSide.owner (h : ClosedSide v C s B Z) (hv : ∀ i g, 0 ≤ v i g)
    {i j : I} {x : G} (hi : i ∈ Z)
    (hx : ∀ g ∈ C, v i g ≤ v i x) (hxi : x ∈ B j) : j ∈ Z.erase s := by
  apply h.reject i hi j
  intro g hg
  apply (hx g hg).trans
  simpa [value] using value_mono_of_nonnegative v hv i (singleton_subset_iff.mpr hxi)

theorem ClosedSide.singles_exact (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) :
    (singles B s Z).biUnion B = Z.biUnion (eligible v C) := by
  apply Subset.antisymm
  · exact (a.single_seats Z).packets_subset.trans
      (biUnion_subset_biUnion_of_subset_left _ ((singles_sub B s Z).trans (erase_subset s Z)))
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hxC,hxF⟩ := mem_eligible.mp hx
  obtain ⟨j,hj⟩ := a.cover x
  have hje := h.owner hv hi hxF hj
  refine mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hje,?_⟩,hj⟩
  rcases a.ordinary j (mem_erase.mp hje).1 with ⟨_,hs⟩ | ⟨y,_,he⟩
  · exact (hxC (hs hj)).elim
  rw [he,card_singleton]

theorem ClosedSide.pure_seats (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) :
    Seats (eligible v C) (singles B s Z) (Z.biUnion (eligible v C)) := by
  rw [← h.singles_exact a hv]
  exact a.single_seats Z

theorem ClosedSide.pair_count (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) (b : Bounds (eligible v C) f univ) :
    (doubles B s Z).card ≤ 2 := by
  have hc := split_card B h.hole
  have he := (h.pure_seats a hv).card_eq
  have := b.proper Z h.proper
  omega

omit [Fintype G] in
theorem ClosedSide.top_subset (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) (hf : ∀ i, f i ∈ C)
    (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i)) :
    Z.image f ⊆ (doubles B s Z).biUnion B := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj⟩ := a.cover (f i)
  exact mem_biUnion.mpr ⟨j,a.double_mem (h.owner hv hi (ht i) hj) (hf i) hj,hj⟩

theorem ClosedSide.exists_release (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) (b : Bounds (eligible v C) f univ) (hc : C.card = 9) :
    ∃ e, e ∉ Z.erase s ∧ (B e).card = 2 := by
  rcases a.missing with ⟨ht,_⟩ | hp
  · by_contra hn
    have hsub : C ⊆ (doubles B s Z).biUnion B ∪ B s := by
      intro x hx
      obtain ⟨j,hj⟩ := a.cover x
      by_cases hs : j = s
      · exact mem_union.mpr (Or.inr (hs ▸ hj))
      have hje : j ∈ Z.erase s := by
        by_contra hnot
        rcases a.ordinary j hs with ⟨hcp,_⟩ | ⟨y,hy,hby⟩
        · exact hn ⟨j,hnot,hcp⟩
        rw [hby,mem_singleton] at hj
        exact hy (hj ▸ hx)
      exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨j,a.double_mem hje hx hj,hj⟩))
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [a.double_card] at h1
    have := h.pair_count a hv b
    omega
  exact ⟨s,notMem_erase s Z,hp⟩

end Pure

/-- Decompose a row set's physical packet inventory into pure and active
labels. -/
theorem index_split (B : I → Finset G) (s : I) (X : Finset I) :
    (X.erase s).biUnion B = (singles B s X).biUnion B ∪ (doubles B s X).biUnion B := by
  rw [← union_biUnion]
  exact congrArg (fun M : Finset I => M.biUnion B)
    (union_sdiff_of_subset (singles_sub B s X)).symm

theorem pool_split (B : I → Finset G) (s : I) (X : Finset I) (e : I) :
    (insert e (X.erase s)).biUnion B = (X.erase s).biUnion B ∪ B e := by
  ext x
  simp [or_comm]

theorem safe_release (a : VacantMenu v C s B) (hp : (B e).card = 2)
    {i : I} {Q : Finset G} (hq : Covers v C (B s) i Q) {x : G} (hx : x ∈ B e) :
    v i x ≤ value v i Q := by
  by_cases he : e = s
  · subst e
    exact hq.pair_atom hp hx
  rcases a.ordinary e he with ⟨_,hc⟩ | ⟨y,_,hy⟩
  · exact hq.1 _ (hc hx)
  rw [hy,card_singleton] at hp
  contradiction

section Pool

variable [Fintype I] [Fintype G]

theorem ClosedSide.pool_size (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) (he : e ∉ Z.erase s) (hp : (B e).card = 2) :
    ((insert e (Z.erase s)).biUnion B).card + (Z.biUnion (eligible v C)).card =
      2 * Z.card := by
  have heq := (h.pure_seats a hv).card_eq
  have hcount := split_card B h.hole
  have hd : Disjoint ((Z.erase s).biUnion B) (B e) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
    exact he ((a.unique _ _ _ hxi hy) ▸ hi)
  have hd' : Disjoint (Z.biUnion (eligible v C)) ((doubles B s Z).biUnion B) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_eligible.mp hi).1 (a.double_sub_C _ hy)
  rw [pool_split,card_union_of_disjoint hd,hp,index_split,
    h.singles_exact a hv,card_union_of_disjoint hd',a.double_card]
  omega

theorem ClosedSide.pool_heads (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) (hp : (B e).card = 2)
    (i : I) (Q : Finset G) (hq : Covers v C (B s) i Q) :
    ∀ x ∈ (insert e (Z.erase s)).biUnion B \ Z.biUnion (eligible v C),
      v i x ≤ value v i Q := by
  intro x hx
  obtain ⟨hm,hno⟩ := mem_sdiff.mp hx
  rw [pool_split,index_split,h.singles_exact a hv] at hm
  rcases mem_union.mp hm with hs | he
  · exact hq.1 _ (a.double_sub_C Z ((mem_union.mp hs).resolve_left hno))
  exact a.safe_release hp hq he

theorem ClosedSide.pool_sub (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) (hf : ∀ i, f i ∈ C)
    (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i)) (e : I) :
    Z.biUnion (withTop (eligible v C) f) ⊆ (insert e (Z.erase s)).biUnion B := by
  rw [neighbours_withTop,pool_split,index_split,h.singles_exact a hv]
  exact (union_subset_union (Subset.refl _) (h.top_subset a hv hf ht)).trans subset_union_left

/-- Inside a defect-three block, every pure neighbour is already seated
there, and both unreached pairs are physically present. -/
theorem ClosedSide.saturate (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) (b : Bounds (eligible v C) f univ)
    (hDZ : D ⊆ Z) (hsD : s ∈ D) (hd : D.card = (D.biUnion (eligible v C)).card + 3) :
    (singles B s D).biUnion B = D.biUnion (eligible v C) ∧
    doubles B s D = doubles B s Z ∧ (doubles B s D).card = 2 := by
  have hm := a.single_seats D
  have hsub := hm.packets_subset.trans
    (biUnion_subset_biUnion_of_subset_left _ ((singles_sub B s D).trans (erase_subset s D)))
  have hpair : doubles B s D ⊆ doubles B s Z := by
    intro i hi
    have h2 := (a.double_shape hi).1
    have hie := erase_subset_erase s hDZ (doubles_sub B s D hi)
    refine mem_sdiff.mpr ⟨hie,?_⟩
    intro hsingle
    have := (mem_filter.mp hsingle).2
    omega
  have h1 := h.pair_count a hv b
  have h2 := card_le_card hpair
  have h3 := split_card B hsD
  have h4 := hm.card_eq
  have h5 := card_le_card hsub
  exact ⟨eq_of_subset_of_card_le hsub (by omega),eq_of_subset_of_card_le hpair
    (by omega),by omega⟩

/-- Exact physical active stock and pure labels, with the top witnesses. -/
theorem ClosedSide.stock (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) (b : Bounds (eligible v C) f univ)
    (hDZ : D ⊆ Z) (hsD : s ∈ D) (hd : D.card = (D.biUnion (eligible v C)).card + 3)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i)) :
    (Z.erase s).biUnion B ∩ C = (D.erase s).biUnion B ∩ C ∧
    ((D.erase s).biUnion B ∩ C).card = 4 ∧
    (D.erase s).biUnion B \ C = D.biUnion (eligible v C) ∧
    D.image f ⊆ (D.erase s).biUnion B ∩ C := by
  obtain ⟨hs,he,hc⟩ := h.saturate a hv b hDZ hsD hd
  have hact (U : Finset I) : (U.erase s).biUnion B ∩ C = (doubles B s U).biUnion B := by
    rw [index_split]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨hx,hxc⟩ := mem_inter.mp hx
      apply (mem_union.mp hx).resolve_left
      intro hp
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ((a.single_seats U).packets_subset hp)
      exact (mem_eligible.mp hi).1 hxc
    exact subset_inter subset_union_right (a.double_sub_C U)
  rw [hact Z,hact D,he,← he]
  refine ⟨rfl,by rw [a.double_card,hc],?_,?_⟩
  · rw [index_split,hs]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨hx,hxc⟩ := mem_sdiff.mp hx
      exact (mem_union.mp hx).resolve_right fun hh => hxc (a.double_sub_C D hh)
    · intro x hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact mem_sdiff.mpr ⟨mem_union_left _ hx,(mem_eligible.mp hi).1⟩
  · rw [he]
    exact (image_mono f hDZ).trans (h.top_subset a hv hf ht)

end Pool

end EFXNPlusFive.VacantMenu
