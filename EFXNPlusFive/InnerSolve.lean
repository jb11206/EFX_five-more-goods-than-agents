import EFXNPlusFive.InnerLow

/-!
# One active pad saved for the outer source

Whether the inner matching succeeds or not, exactly one atom of the
old interior stock is returned. In the failed case it need not be the
fourth atom of the original quartet.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U L M : Finset G} {P Z Y R T : Finset I}
  {s r t e : I} {N : I → Finset G} {f : I → G} {d : G}
  [DecidableEq G] [DecidableEq I]

theorem Inner.stock (a : Inner v C U s P Z N) (hd : N s = insert d U) (hdu : d ∉ U) :
    Z.biUnion N = insert d (Z.biUnion (offer s N U)) ∧ d ∉ Z.biUnion (offer s N U) := by
  have hrest : (Z.erase s).biUnion N = (Z.erase s).biUnion (offer s N U) :=
    biUnion_congr rfl (fun i hi => (offer_off _ (mem_erase.mp hi).1).symm)
  constructor
  · have heq (A : I → Finset G) :
        Z.biUnion A = A s ∪ (Z.erase s).biUnion A := by
      rw [← biUnion_insert, insert_erase a.here]
    rw [heq N, heq (offer s N U), hrest, hd, offer_here]
    ext g; simp only [mem_union, mem_insert]; tauto
  · intro hm
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hm
    by_cases his : i = s
    · subst i; rw [offer_here] at hi; exact hdu hi
    rw [offer_off _ his] at hi
    exact his (a.unique _ _ _ hi (by rw [hd]; exact mem_insert_self _ _))

theorem Inner.combine (a : Inner v C U s P Z N)
    (hd : N s = insert d U) (hdu : d ∉ U) (hs : s ∈ Y) (hy : Y ⊆ Z)
    (he : e ∈ Z \ Y)
    (low : let L := insert d ((insert e (Y.erase s)).biUnion N)
           ∃ p ∈ L, p ∈ C ∧ Filled v C U Y (L.erase p))
    (outer : Filled v C U (Z \ Y) (((Z \ Y.erase s).erase e).biUnion (offer s N U))) :
    ∃ p ∈ Z.biUnion N, p ∈ C ∧ Filled v C U Z ((Z.biUnion N).erase p) := by
  let X := offer s N U
  let R := insert e (Y.erase s)
  let T := (Z \ Y.erase s).erase e
  let L := insert d (R.biUnion N)
  let M := T.biUnion X
  have hR : R ⊆ Z := insert_subset (mem_sdiff.mp he).1 ((erase_subset _ _).trans hy)
  have hT : T = Z \ R := (sdiff_insert Z (Y.erase s) e).symm
  have hTZ : T ⊆ Z := hT ▸ sdiff_subset
  have hsn : s ∉ R := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact (mem_sdiff.mp he).2 (h ▸ hs)
    · exact notMem_erase _ _ h
  have hrx : R.biUnion N = R.biUnion X :=
    biUnion_congr rfl fun i hi => (offer_off (s:=s) i (fun h => hsn (h ▸ hi))).symm
  obtain ⟨hstock, hnot⟩ := a.stock hd hdu
  have hsep : Disjoint L M := by
    apply disjoint_left.mpr
    intro x hx hm
    rcases mem_insert.mp hx with h | h
    · subst x
      exact hnot (biUnion_subset_biUnion_of_subset_left X hTZ hm)
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp h
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hm
    have hxn : x ∈ N j := by
      by_cases hjs : j = s
      · subst j; unfold X at hxj; rw [offer_here] at hxj; exact a.sub hxj
      unfold X at hxj; rwa [offer_off _ hjs] at hxj
    rw [hT] at hj
    exact (mem_sdiff.mp hj).2 ((a.unique _ _ _ hxi hxn) ▸ hi)
  have hall : Z.biUnion N = L ∪ M := by
    have heq : Z.biUnion X = R.biUnion X ∪ T.biUnion X := by
      rw [← union_biUnion, hT, union_sdiff_of_subset hR]
    change Z.biUnion N = insert d (R.biUnion N) ∪ T.biUnion X
    rw [hstock, hrx]
    change insert d (Z.biUnion X) = _
    rw [heq]
    ext x; simp only [mem_insert, mem_union]; tauto
  obtain ⟨p, hp, hpc, hfill⟩ := low
  have hn : p ∉ M := disjoint_left.mp hsep hp
  have hnew : (Z.biUnion N).erase p = L.erase p ∪ M := by
    rw [hall]
    ext x
    by_cases h : x = p
    · subst x; simp [hn]
    · simp [h]
  have hdis : Disjoint (L.erase p) M := hsep.mono_left (erase_subset _ _)
  have merged := fuse hfill outer (show Disjoint Y (Z \ Y) from disjoint_sdiff) hdis
  rw [union_sdiff_of_subset hy] at merged
  exact ⟨p, by rw [hall]; exact mem_union_left _ hp, hpc, by rwa [hnew]⟩

variable [Fintype G]

theorem Inner.solve (a : Inner v C U s P Z N) (hv : ∀ i g, 0 ≤ v i g)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (rank : ∀ Y ⊆ Z, s ∈ Y → ShutInner v C U s N Y →
      Y.card ≤ (Y.biUnion (eligible v C)).card + 2 ∧ MatchOn (withTop (eligible v C) f) Y) :
    ∃ p ∈ Z.biUnion N, p ∈ C ∧ Filled v C U Z ((Z.biUnion N).erase p) := by
  obtain ⟨d, hdN, hdu, hd⟩ := a.single
  by_cases h : Seats (restricted v C U s N Z) Z Z
  · obtain ⟨he, hn⟩ := a.stock hd hdu
    exact ⟨d, mem_biUnion.mpr ⟨s, a.here, hdN⟩, a.quartet.2 hdN,
      by rw [he, erase_insert hn]; exact a.slot_fill hv h⟩
  obtain ⟨Y, hy, hs, cov, closed, release⟩ := a.cut hv h
  obtain ⟨hcap, hm⟩ := rank Y hy hs closed
  have hpair : ∃ e ∈ P, e ∉ Y := by
    by_contra hn
    have hsub : P ⊆ Y.erase s := subset_erase.mpr
      ⟨fun i hi => by_contra (fun h => hn ⟨i, hi, h⟩), a.hole⟩
    have hc := card_sdiff_add_card_eq_card hsub
    rw [(a.old_pure closed).card_eq, a.two] at hc
    have hsy := card_erase_add_one hs
    omega
  obtain ⟨e, he, hey⟩ := hpair
  have hez := mem_sdiff.mpr ⟨a.held he, hey⟩
  exact a.combine hd hdu hs hy hez (a.low hv hf ht hs closed cov hm hd he hey)
    (a.slot_fill hv (release _ hez))

#print axioms Inner.solve
end EFXNPlusFive.FreeHole
