import EFXNPlusFive.TwoTicketProtection

/-!
# Excluding the two-triple blocked witness in the flexible case

The same original paid placement is used for both strict comparisons.
The remount keeps every old exterior singleton on its owner and places
one triple at the sole remaining exterior row. All interior positions
may change: their prices are above the half-sum cap in either placement.
-/

namespace EFXNPlusFive.TwoFlexibleReduction
open Finset Matching PaidFour TwoTops

variable {I G : Type*} [Fintype G] [DecidableEq G]
  {v : I → G → ℝ} {C U Q A B : Finset G} {P Z R : Finset I}
  {f b : I → G} {t : I} {W : I → Finset G}

theorem Cut.strict_at_hole (c : Cut v C U W Z R t b) (u : PaidThree v C P W)
    (hv : ∀ i g, 0 ≤ v i g) (hf : ∀ i, f i ∈ C) (h6 : U.card = 6)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (move : ∀ {i}, i ∉ Z → i ≠ t → ∃ d, Move v C U W R t i b d)
    (hQ : Q ⊆ U) (hsize : Q.card = 3)
    (low : ∀ j ∈ Z, value v j Q < v j (f j))
    (want : ∃ i, value v i (W i) < value v i Q) :
    value v t (W t) < value v t Q := by
  obtain ⟨i, hi⟩ := want
  have hz : i ∉ Z :=
    fun h => (u.paid i _ (hf i)).not_gt (hi.trans (low i h))
  by_cases hit : i = t
  · rwa [hit] at hi
  have guard (j : I) (hj : j ∈ Z) (g : G) (_hg : g ∈ Q) :
      value v j (Q.erase g) ≤ v j (b j) := by
    have hjt : j ≠ t := fun he => c.outside (he ▸ hj)
    exact (value_mono_of_nonnegative v hv j (erase_subset _ _)).trans
      ((low j hj).le.trans (c.paid j hjt _ (hf j)))
  have hle := c.protect_triple hv h6 no no4 move hQ hsize guard hz hit
  have hlt : v i (b i) < value v i Q := by simpa [c.old i hz hit, value] using hi
  exact (hle.not_gt hlt).elim

variable [Fintype I] [DecidableEq I]

omit [Fintype G] in
/-- No proper row set can have deficiency three. A proper homogeneous
row set has deficiency at most one. -/
theorem flexible_bound {N : I → Finset G} {S : Finset G}
    (hflex : RankSplit.TwoFlexible N f univ S) (hproper : Z ≠ univ) :
    Z.card ≤ (Z.biUnion N).card + (Z.image f).card ∧
      (Z.image f).card ≤ 2 := by
  obtain ⟨s, hs, hout⟩ := (ssubset_iff_of_subset (subset_univ Z)).mp
    (ssubset_of_subset_of_ne (subset_univ Z) hproper)
  have hsub : Z ⊆ univ.erase s := subset_erase.mpr ⟨subset_univ _, hout⟩
  have hc := ((hflex.2 s hs).matchOn.mono hsub).card_le
  rw [neighbours_withTop] at hc
  exact ⟨hc.trans (card_union_le _ _),
    (card_le_card (image_mono f (subset_univ Z))).trans_eq hflex.1⟩

/-- The capped optimum cannot have an original-price two-hole block
rejecting two triples which are each strictly wanted somewhere. -/
theorem Selected.unblocked (a : Selected v C (C \ univ.image f) P W)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (hf : ∀ i, f i ∈ C) (htop : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hflex : RankSplit.TwoFlexible (eligible v C) f univ (univ \ C))
    (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ¬ Blocked v C f W Z A B := by
  intro w
  let U := C \ univ.image f
  have hpart : A ∪ B = U := w.partition hv h8 hf hflex
  have h6 : U.card = 6 := by
    rw [← hpart, card_union_of_disjoint w.apart, w.left.1, w.right.1]
  have hA : A ⊆ U := by rw [← hpart]; exact subset_union_left
  have hB : B ⊆ U := by rw [← hpart]; exact subset_union_right
  obtain ⟨t, R, b, c⟩ := make_cut a.paid hf htop hflex w.proper w.gap
  have move : ∀ {i}, i ∉ Z → i ≠ t → ∃ d, Move v C U W R t i b d :=
    fun hi hit => c.move a hv h8 no no4 hi hit
  have ha := c.strict_at_hole a.paid hv hf h6 no no4 move hA w.left.1
    (fun j hj => (w.low j hj).1) w.wantA
  have hb := c.strict_at_hole a.paid hv hf h6 no no4 move hB w.right.1
    (fun j hj => (w.low j hj).2) w.wantB
  have hcount : R.card ≤ (U \ A).card := by
    rw [c.two, card_sdiff_of_subset hA, h6, w.left.1]
    omega
  obtain ⟨X, hx⟩ := c.toBase.dress hv (Subset.refl C) hA c.hole hcount
    c.active c.paid (fun g hg => (a.paid.paid t g hg).trans ha.le)
  have hguard (j : I) (hj : j ≠ t) (g : G) (hg : g ∈ A) :
      value v j (A.erase g) ≤ v j (b j) := by
    by_cases hz : j ∈ Z
    · exact (value_mono_of_nonnegative v hv _ (erase_subset _ _)).trans
        ((w.low _ hz).1.le.trans (c.paid j hj _ (hf j)))
    · have hc : (A.erase g).card = 2 := by rw [card_erase_of_mem hg, w.left.1]
      exact c.protect_pair hv h6 no4 move ((erase_subset g A).trans hA) hc hz hj
  have hnew := hx.three c.two w.left.1 hv hguard
  refine a.no_remount w hpart hf hnew ?_ ha hb ?_
  · intro j hj hjt
    have hn : j ∉ insert t R := fun hh =>
      (mem_insert.mp hh).elim hjt (fun hr => hj (c.inner hr))
    exact (hx.bare j hn).2.trans (c.old j hj hjt).symm
  · rwa [hx.hole]

/-- From an actual paid-three seed, select one unblocked placement.
This is the selector and blocked-witness exclusion, not the subsequent
free-hole completion theorem. -/
theorem choose_unblocked (u : PaidThree v C P W)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (hf : ∀ i, f i ∈ C) (htop : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hflex : RankSplit.TwoFlexible (eligible v C) f univ (univ \ C))
    (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∃ P' X, Selected v C (C \ univ.image f) P' X ∧ Quartet.Clear (edge v X) ∧
      ∀ Z A B, ¬ Blocked v C f X Z A B := by
  obtain ⟨P', X, h⟩ := select u (C \ univ.image f)
  exact ⟨P', X, h, h.clear, fun _ _ _ => h.unblocked hv h8 hf htop hflex no no4⟩

#print axioms flexible_bound
#print axioms Cut.strict_at_hole
#print axioms Selected.unblocked
#print axioms choose_unblocked
end EFXNPlusFive.TwoFlexibleReduction
