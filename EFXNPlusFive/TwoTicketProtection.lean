import EFXNPlusFive.TwoTicketPath

/-!
# Buying the low pairs and triples on the exterior

If the first singleton would not afford a head of the target triple at t,
keep that head at t and promote the singleton in its original position.
This already makes four paid pairs. No second path search is needed.
-/

namespace EFXNPlusFive.TwoFlexibleReduction
open Finset

variable {I G : Type*} [DecidableEq G] {v : I → G → ℝ} {C U Q : Finset G}
  {Z R : Finset I} {b d : I → G} {t i : I} {W : I → Finset G}

omit [DecidableEq G] in
/-- All nonclaimants buy the very first label after the path exchange. -/
theorem Move.guard (m : Move v C U W R t i b d) :
    ∀ j, j ≠ i → v j (d t) ≤ v j (d j) := by
  intro j hji
  by_cases hjt : j = t
  · subst j
    exact le_rfl
  · exact (m.first j hjt).trans (m.gain j hji hjt)

omit [DecidableEq G] in
theorem Move.at_claimant (m : Move v C U W R t i b d) (hit : i ≠ t)
    (hgt : v i (b i) < value v i Q) :
    v i (d t) ≤ value v i Q := (m.first i hit).trans hgt.le

theorem Cut.protect_pair (c : Cut v C U W Z R t b)
    (hv : ∀ i g, 0 ≤ v i g) (h6 : U.card = 6)
    (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (move : ∀ {i}, i ∉ Z → i ≠ t → ∃ d, Move v C U W R t i b d)
    (hQ : Q ⊆ U) (hsize : Q.card = 2)
    (hi : i ∉ Z) (hit : i ≠ t) : value v i Q ≤ v i (b i) := by
  classical
  by_contra h
  have hgt := lt_of_not_ge h
  obtain ⟨d, m⟩ := move hi hit
  exact no4 (m.base.promote_pair hv h6 (Ne.symm hit) c.hole hQ hsize
    (fun g hg => (c.paid i hit g hg).trans hgt.le) m.guard (m.at_claimant hit hgt))

/-- The pair fallback is made with the old first-label holder. We
recover its actual index from the base image using the
outside/active distinction, without identifying it with the claimant. -/
theorem Cut.protect_first (c : Cut v C U W Z R t b)
    (hv : ∀ i g, 0 ≤ v i g) (h6 : U.card = 6)
    (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (m : Move v C U W R t i b d) (hit : i ≠ t)
    (hQ : Q ⊆ U) (hsize : Q.card = 2) : value v t Q ≤ v t (d t) := by
  classical
  have hx : d t ∉ C := fun h => c.hole ((m.base.active t (Ne.symm hit)).1 h)
  obtain ⟨r, hrt, he⟩ := (c.image (d t)).1 (fun hu => hx (c.low hu))
  have hr : r ∉ R := fun hm => hx (he ▸ (c.active r hrt).2 hm)
  by_contra h
  have hlt := lt_of_not_ge h
  refine no4 (c.toBase.promote_pair hv h6 hrt hr hQ hsize ?_ ?_ ?_)
  · exact fun g hg => (m.base.paid t (Ne.symm hit) g hg).trans hlt.le
  · rw [he]; exact m.first
  · rw [he]; exact hlt.le

theorem Cut.protect_triple [Fintype G] (c : Cut v C U W Z R t b)
    (hv : ∀ i g, 0 ≤ v i g) (h6 : U.card = 6)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (move : ∀ {i}, i ∉ Z → i ≠ t → ∃ d, Move v C U W R t i b d)
    (hQ : Q ⊆ U) (hsize : Q.card = 3)
    (guard : ∀ j ∈ Z, ∀ g ∈ Q, value v j (Q.erase g) ≤ v j (b j))
    (hi : i ∉ Z) (hit : i ≠ t) : value v i Q ≤ v i (b i) := by
  classical
  by_contra h
  have hgt := lt_of_not_ge h
  obtain ⟨d, m⟩ := move hi hit
  apply no
  refine m.base.promote_triple hv h6 (Ne.symm hit) c.hole hQ hsize
    (fun g hg => (c.paid i hit g hg).trans hgt.le) m.guard (m.at_claimant hit hgt) ?_
  intro j hji g hg
  have hs : Q.erase g ⊆ U := (erase_subset _ _).trans hQ
  have hc : (Q.erase g).card = 2 := by rw [card_erase_of_mem hg, hsize]
  by_cases hjt : j = t
  · subst j
    exact c.protect_first hv h6 no4 m hit hs hc
  apply le_trans _ (m.gain j hji hjt)
  by_cases hj : j ∈ Z
  · exact guard j hj g hg
  · exact c.protect_pair hv h6 no4 move hs hc hj hjt

#print axioms Cut.protect_pair
#print axioms Cut.protect_first
#print axioms Cut.protect_triple
end EFXNPlusFive.TwoFlexibleReduction
