import EFXNPlusFive.OneSideMixedShunt

/-!
# A local two-ticket exchange by Hall

Let one buyer per physical row choose among a fixed set B of labels
and one of two tickets h,k. If a pure source reaches the current
k-holder through strict whole transfers, that source can be replaced
by h while keeping a k-buyer. The two tickets need not have disjoint
buyer sets. No simultaneous path-disjointness assumption is needed.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching

variable {I G : Type*} [DecidableEq G] {M T : Finset I} {L B Q : Finset G}
    {N : I → Finset G} {c : I → G} {h k g : G} {i a r : I}

/-- A total notation for a seating, with no condition off M. -/
structure Board (N : I → Finset G) (M : Finset I) (L : Finset G) (c : I → G) : Prop where
  inj : Set.InjOn c ↑M
  edge : ∀ i ∈ M, c i ∈ N i
  rangeEq : M.image c = L

namespace Board
theorem obtain_of_seats (g : G) (m : Seats N M L) : ∃ c, Board N M L c := by
  classical
  obtain ⟨d,hinj,hedge,him⟩ := m
  let c (i) := if hi : i ∈ M then d ⟨i,hi⟩ else g
  have hc (i) (hi : i ∈ M) : c i = d ⟨i,hi⟩ := dite_eq_left hi
  refine ⟨c,?_,fun i hi => by rw [hc i hi]; exact hedge _,?_⟩
  · intro i hi j hj he
    rw [hc i hi,hc j hj] at he
    exact congrArg Subtype.val (hinj he)
  · rw [← him]; ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨⟨i,hi⟩,mem_attach _ _,(hc i hi).symm⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨i,i.2,hc i i.2⟩

variable (b : Board N M L c)
include b

theorem mem (hi : i ∈ M) : c i ∈ L := by
  rw [← b.rangeEq]; exact mem_image_of_mem _ hi

theorem get (hg : g ∈ L) : ∃ i ∈ M, c i = g := by
  rw [← b.rangeEq] at hg; exact mem_image.mp hg

theorem size : M.card = L.card := by rw [← b.rangeEq,card_image_of_injOn b.inj]

theorem sub {N' : I → Finset G} (hm : T ⊆ M) (hQ : Q ⊆ L)
    (he : ∀ i ∈ M, i ∈ T ↔ c i ∈ Q)
    (hel : ∀ i ∈ T, c i ∈ N' i) : Seats N' T Q := by
  refine ⟨fun i => c i,fun i j h => Subtype.ext (b.inj (hm i.2) (hm j.2) h),
    fun i => hel _ i.2,?_⟩
  ext g
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (he _ (hm i.2)).mp i.2
  · intro h
    obtain ⟨i,hi,rfl⟩ := b.get (hQ h)
    exact mem_image.mpr ⟨⟨i,(he _ hi).mpr h⟩,mem_attach _ _,rfl⟩

variable [Fintype I]

def Step (u : I → G → ℝ) (M : Finset I) (c : I → G) (i j : I) : Prop :=
  i ∈ M ∧ j ∈ M ∧ u i (c i) < u i (c j)

omit b in
theorem best [Fintype G] (g : G) (s : Seats N M L)
    (u : I → G → ℝ) (up : ∀ i ∈ M, ∀ x ∈ N i, ∀ y, u i x ≤ u i y → y ∈ N i) :
    ∃ c, Board N M L c ∧ Quartet.Clear (Step u M c) := by
  classical
  obtain ⟨d,hd⟩ := obtain_of_seats g s
  let T := univ.filter (fun c => Board N M L c)
  let score (c : I → G) := ∑ i ∈ M, u i (c i)
  obtain ⟨c,hc,hmax⟩ := exists_max_image T score
    ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  have w := (mem_filter.mp hc).2
  refine ⟨c,w,Quartet.clear_of_no_rotation ?_⟩
  intro σ hσ hh
  obtain ⟨j,hj⟩ := hh
  have hM (i) (hi : i ∈ M) : σ i ∈ M :=
    (hσ i).elim (fun e => e.symm ▸ hi) (fun e => e.2.1)
  have hval (i) : u i (c i) ≤ u i (c (σ i)) :=
    (hσ i).elim (fun e => by rw [e]) (fun e => e.2.2.le)
  have he : M.image σ = M := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr hM)
    rw [card_image_of_injective _ σ.injective]
  have hv : Board N M L (c ∘ σ) := by
    refine ⟨fun i hi j hj e => σ.injective (w.inj (hM _ hi) (hM _ hj) e),
      fun i hi => up i hi _ (w.edge _ hi) _ (hval _),?_⟩
    rw [← image_image,he,w.rangeEq]
  exact (hmax (c ∘ σ) (mem_filter.mpr ⟨mem_univ _,hv⟩)).not_gt
    (sum_lt_sum (fun i _ => hval i) ⟨j,hj.1,hj.2.2⟩)

omit b in
/-- On sets containing the k-holder, keep the old h-seating and count
k against a possible loss of g. On all other sets rotate from g to k.
Only this one path in the actual board c is required. -/
theorem exchange {R : I → I → Prop} (u : Board N M (insert k B) c)
    (w : Seats N M (insert h B)) (hk : k ∉ B) (hh : h ∉ B) (hk' : k ≠ h)
    (hr : r ∈ M) (hg : c r ∈ B) (ha : a ∈ M) (hak : c a = k)
    (clear : Quartet.Clear R) (path : Quartet.Walk R r a)
    (hR : ∀ i j, R i j → j ∈ M ∧ c j ∈ N i) :
    Seats N M (insert h (insert k (B.erase (c r)))) := by
  let Q := insert h (insert k (B.erase (c r)))
  have hek : k ∉ B.erase (c r) := fun h => hk (mem_of_mem_erase h)
  have heh : h ∉ insert k (B.erase (c r)) :=
    fun h => hh (mem_of_mem_erase ((mem_insert.mp h).resolve_left hk'.symm))
  apply seats_of_restricted_hall
  · rw [card_insert_of_notMem heh,card_insert_of_notMem hek,card_erase_add_one hg,
      u.size,card_insert_of_notMem hk]
  intro Y hy
  by_cases hya : a ∈ Y
  · obtain ⟨P,hP,w'⟩ := w.restrict hy
    have hnk : k ∉ P := fun h' => hk ((mem_insert.mp (hP h')).resolve_left hk')
    have hke : k ∉ P.erase (c r) := fun h' => hnk (mem_of_mem_erase h')
    have hsub : insert k (P.erase (c r)) ⊆ Y.biUnion N ∩ Q := by
      apply insert_subset
      · exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨a,hya,hak ▸ u.edge _ ha⟩,
          mem_insert_of_mem (mem_insert_self _ _)⟩
      intro g h'
      obtain ⟨hne,hg'⟩ := mem_erase.mp h'
      refine mem_inter.mpr ⟨w'.packets_subset hg',?_⟩
      rcases mem_insert.mp (hP hg') with he | ht
      · exact mem_insert.mpr (Or.inl he)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne,ht⟩))
    apply le_trans _ (card_le_card hsub)
    rw [w'.card_eq,card_insert_of_notMem hke]
    by_cases hr' : c r ∈ P
    · exact (card_erase_add_one hr').ge
    · rw [erase_eq_of_notMem hr']; omega
  obtain ⟨σ,hσ⟩ := Quartet.route clear path
  have hf (i) (hi : i ∈ Y) : σ i ∈ M ∧ c (σ i) ∈ N i := by
    rcases hσ.loose i (fun e => hya (e ▸ hi)) with he | he
    · rw [he]; exact ⟨hy hi,u.edge _ (hy hi)⟩
    exact hR _ _ he
  apply card_le_card_of_injOn (c ∘ σ)
  · intro i hi
    have hin : c (σ i) ≠ c r := fun e =>
      hya ((σ.injective ((u.inj (hf i hi).1 hr e).trans hσ.endslot.symm)) ▸ hi)
    refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,(hf i hi).2⟩,mem_insert_of_mem ?_⟩
    rcases mem_insert.mp (u.mem (hf i hi).1) with he | he
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert_of_mem (mem_erase.mpr ⟨hin,he⟩)
  · exact fun i hi j hj e => σ.injective (u.inj (hf i hi).1 (hf j hj).1 e)

#print axioms best
#print axioms exchange
end Board
end EFXNPlusFive.OneSide
