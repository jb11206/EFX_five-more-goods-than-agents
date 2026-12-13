import EFXNPlusFive.OneSideMixedCut

/-!
# The mixed two-triple price test using only paid pairs

When the crossing occurs, both triples strictly improve the same
exterior row t. No low pair strictly improves that row: seating that
pair at t would improve the half-total cap, with the two new ticket
positions only paired, not tripled.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops
open EFXNPlusFive.TwoFlexibleReduction (capped Move Blocked Dressed)

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [dg : DecidableEq G]
    {v : I → G → ℝ} {C L U Y J : Finset G} {h : G} {t i : I}
    {P D Z R : Finset I} {W : I → Finset G} {f b : I → G}

theorem Cap222.forbid (w : Cap222 v C (C \ univ.image f) P W)
    (x : Crossing v C f W D Z Y U) (top : Tops v C f)
    (ha : value v t (W t) < value v t Y) (hb : value v t (W t) < value v t U)
    {Q : Finset I} {V : I → Finset G} (hv : PaidThree v C Q V)
    (hp : ∀ i ∈ Q, (V i).card = 2)
    (hkeep : ∀ i ∉ Z, i ≠ t → value v i (W i) ≤ value v i (V i))
    (hgt : value v t (W t) < value v t (V t)) : False := by
  let L := C \ univ.image f
  have hsum (i : I) : value v i L = value v i Y + value v i U := by
    unfold L
    rw [← x.partition]
    exact sum_union x.apart
  have hlt : value v t (W t) < value v t L / 2 := by
    rw [hsum]
    linarith
  have hstrict : min (value v t (W t)) (value v t L / 2) <
      min (value v t (V t)) (value v t L / 2) := by
    rw [min_eq_left hlt.le]
    exact lt_min hgt hlt
  apply (w.cap hv hp).not_gt
  apply sum_lt_sum _ ⟨t,mem_univ _,hstrict⟩
  intro i _
  by_cases hi : i ∈ Z
  · have hpaid := hv.paid i (f i) (top.mem i)
    obtain ⟨hA,hB⟩ := x.low i hi
    have hle : value v i L / 2 ≤ value v i (V i) := by rw [hsum]; linarith
    rw [min_eq_right hle]
    exact min_le_right _ _
  by_cases hit : i = t
  · subst i; exact hstrict.le
  exact min_le_min_right _ (hkeep i hi hit)

omit [Fintype I] [Fintype G] in
theorem dressed_pairs {X : I → Finset G} (a : Dressed v C L J R t b X)
    (hv : ∀ i g, 0 ≤ v i g) (hr : R.card = 2) (h2 : J.card = 2) :
    PaidThree v C (insert t R) X ∧ ∀ i ∈ insert t R, (X i).card = 2 := by
  have ht (i) (hi : i ∈ insert t R) : (X i).card = 2 ∧ X i ⊆ C := by
    rcases mem_insert.mp hi with rfl | hi
    · rw [a.hole]; exact ⟨h2,a.range⟩
    · exact a.pair i hi
  refine ⟨⟨by rw [card_insert_of_notMem a.distinct,hr],fun i hi =>
    ⟨(ht i hi).1.ge,(ht i hi).2⟩,fun i hi => ⟨b i,a.bare i hi⟩,
    a.outside,a.unique,a.paid,?_⟩,fun i hi => (ht i hi).1⟩
  intro inst i j
  cases Subsingleton.elim dg inst
  by_cases hj : j ∈ insert t R
  · exact @Early.covers_of_atoms I G dg v hv i (X i) (X j) (ht j hj).1.le (fun g hg => a.paid i g ((ht j hj).2 hg))
  · exact @Early.covers_of_bare I G dg v hv i (X i) (X j) (by rw [(a.bare j hj).2,card_singleton])

structure Counter (v : I → G → ℝ) (C : Finset G) (f : I → G)
    (W : I → Finset G) (D Z : Finset I) (Y U : Finset G)
    (R : Finset I) (t : I) (b : I → G) : Prop extends Minimal v C f W D Z Y U where
  ticket : TwoFlexibleReduction.Cut v C (C \ univ.image f) W Z R t b
  first : value v t (W t) < value v t Y
  second : value v t (W t) < value v t U
  protect : ∀ i ∉ Z, i ≠ t → value v i Y ≤ value v i (W i) ∧ value v i U ≤ value v i (W i)
  pairs : ∀ i ∉ Z, ∀ J ⊆ C \ univ.image f, J.card = 2 → value v i J ≤ value v i (W i)

theorem Minimal.counter (x : Minimal v C f W D Z Y U)
    (w : Cap222 v C (C \ univ.image f) P W) (top : Tops v C f)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ a, IsEFX v a) (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∃ R t b, Counter v C f W D Z Y U R t b := by
  let L := C \ univ.image f
  have h6 : L.card = 6 := by
    unfold L
    rw [← x.partition,card_union_of_disjoint x.apart,x.left.1,x.right.1]
  have hY : Y ⊆ L := by unfold L; rw [← x.partition]; exact subset_union_left
  have hU : U ⊆ L := by unfold L; rw [← x.partition]; exact subset_union_right
  obtain ⟨t,R,b,c⟩ := x.ticket_cut w.paid top
  have move : ∀ {i}, i ∉ Z → i ≠ t → ∃ d, Move v C L W R t i b d :=
    fun hi hit => Cap222.move c w hv h8 no no4 hi hit
  have ha := c.strict_at_hole w.paid hv top.mem h6 no no4 move hY x.left.1
    (fun j hj => (x.low j hj).1) x.wantA
  have hb := c.strict_at_hole w.paid hv top.mem h6 no no4 move hU x.right.1
    (fun j hj => (x.low j hj).2) x.wantB
  refine ⟨R,t,b,x,c,ha,hb,?_,?_⟩
  · intro i hi hit
    have protect (Q : Finset G) (hq : Q ⊆ L) (hc : Q.card = 3)
        (low : ∀ j ∈ Z, value v j Q < v j (f j)) :
        value v i Q ≤ value v i (W i) := by
      have hg (j) (hj : j ∈ Z) (g) (_ : g ∈ Q) : value v j (Q.erase g) ≤ v j (b j) :=
        (value_mono_of_nonnegative v hv _ (erase_subset _ _)).trans
          ((low j hj).le.trans (c.paid j (fun e => c.outside (e ▸ hj)) _ (top.mem j)))
      simpa [c.old i hi hit,value] using c.protect_triple hv h6 no no4 move hq hc hg hi hit
    exact ⟨protect _ hY x.left.1 (fun j hj => (x.low j hj).1),
      protect _ hU x.right.1 (fun j hj => (x.low j hj).2)⟩
  · intro i hi J hJ h2
    by_cases hit : i = t
    · subst i
      by_contra! hgt
      have hcnt : R.card ≤ (L \ J).card := by
        rw [c.two,card_sdiff_of_subset hJ,h6,h2]
        omega
      obtain ⟨X,hX⟩ := c.toBase.dress hv (Subset.refl C) hJ c.hole hcnt c.active c.paid
        (fun g hg => (w.paid.paid t g hg).trans hgt.le)
      obtain ⟨hp,hpair⟩ := dressed_pairs hX hv c.two h2
      apply w.forbid x.toCrossing top ha hb hp hpair _ (by rw [hX.hole]; exact hgt)
      intro j hj hjt
      have hjr : j ∉ insert t R := fun h =>
        hj (c.inner ((mem_insert.mp h).resolve_left hjt))
      rw [c.old j hj hjt,(hX.bare j hjr).2]
    · simpa [c.old i hi hit,value] using c.protect_pair hv h6 no4 move hJ h2 hi hit

#print axioms Cap222.forbid
#print axioms Minimal.counter
end EFXNPlusFive.OneSide
