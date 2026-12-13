import EFXNPlusFive.TwoTicketPadding

/-!
# A real exterior source and the path to a claimant

Restrict the strict whole-packet relation to the exterior singleton rows.
A source in this induced graph costs at most the incumbent price at
every such row. Its only possible outside strict buyer is the exceptional
row t. Moving along the path therefore guards the very label being padded.
-/

namespace EFXNPlusFive.TwoFlexibleReduction
open Finset

variable {I G : Type*} {v : I → G → ℝ} {C U Q : Finset G}
  {P Z R : Finset I} {b d : I → G} {t i : I} {W : I → Finset G}

/-- Information retained by the physical path exchange from t to i. -/
structure Move (v : I → G → ℝ) (C U : Finset G) (W : I → Finset G)
    (R : Finset I) (t i : I) (b d : I → G) : Prop where
  base : Base v C U R i d
  gain : ∀ j, j ≠ i → j ≠ t → v j (b j) ≤ v j (d j)
  first : ∀ j, j ≠ t → v j (d t) ≤ v j (b j)
  first_slot : ∃ r, W r = {d t}

variable [Fintype G] [DecidableEq G]

/-- In a paid-three inventory on eight labels, either all three active
packets are pairs or a vacancy leaves at most one unassigned atom. -/
theorem bare_wanted (u : PaidThree v C P W) (hv : ∀ i g, 0 ≤ v i g)
    (h8 : C.card = 8) (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) {r : I} {q : G}
    (hr : W r = {q}) : ∃ j, edge v W j r := by
  classical
  by_contra hn
  have hsrc (j : I) : value v j (W r) ≤ value v j (W j) :=
    le_of_not_gt (fun h => hn ⟨j, h⟩)
  have hrp : r ∉ P := by
    intro h
    have hc := (u.active r h).1
    rw [hr, card_singleton] at hc
    omega
  have unassigned : ∃ x, ∀ j, x ∉ W j := by
    by_contra h
    apply no
    apply exists_efx_of_bundles v W _ u.unique u.efx
    intro x
    by_contra hh
    exact h ⟨x, fun j hj => hh ⟨j, hj⟩⟩
  obtain ⟨x, hx⟩ := unassigned
  have hxc : x ∈ C := by
    by_contra hh
    obtain ⟨j, hj⟩ := u.outside x hh
    exact hx j hj
  by_cases hp : ∀ j ∈ P, (W j).card = 2
  · obtain ⟨g, _, X, hX⟩ := u.bare_exit_of_three_pairs hv hp hxc hx hrp hsrc
    exact no4 ⟨_, _, X, hX⟩
  have hsub : P.biUnion W ⊆ C :=
    biUnion_subset_iff_forall_subset.mpr fun j hj => (u.active j hj).2
  have hdis : (↑P : Set I).PairwiseDisjoint W := by
    intro j _ k _ hjk
    exact disjoint_left.mpr (fun {g} hg hg' => hjk (u.unique _ _ _ hg hg'))
  have hgt : 6 < (P.biUnion W).card := by
    have hex : ∃ j ∈ P, 2 < (W j).card := by
      by_contra h
      exact hp (fun j hj => le_antisymm (le_of_not_gt (fun hlt => h ⟨j, hj, hlt⟩))
        (u.active j hj).1)
    have hsum : (∑ _j ∈ P, 2 : ℕ) < ∑ j ∈ P, (W j).card :=
      sum_lt_sum (fun j hj => (u.active j hj).1) hex
    rw [card_biUnion hdis]
    simpa [u.three] using hsum
  have hfree : x ∈ C \ P.biUnion W := by
    refine mem_sdiff.mpr ⟨hxc, ?_⟩
    intro hm
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hm
    exact hx j hj
  have hone : C \ P.biUnion W = {x} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hfree)
    rw [card_singleton, card_sdiff_of_subset hsub]
    omega
  apply no
  apply u.bare_exit_of_one_spare hv hxc hx _ hrp hsrc
  intro y hy
  by_cases hyc : y ∈ C
  · have hm : y ∈ P.biUnion W := by
      by_contra hh
      have he : y ∈ C \ P.biUnion W := mem_sdiff.mpr ⟨hyc, hh⟩
      rw [hone, mem_singleton] at he
      exact hy he
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hm
    exact ⟨j, hj⟩
  · exact u.outside y hyc


variable [Fintype I]

/-- Only the old exterior singletons occur in this graph. -/
def ExteriorEdge (v : I → G → ℝ) (W : I → Finset G) (Z : Finset I)
    (t j k : I) : Prop :=
  (j ∉ Z ∧ j ≠ t) ∧ (k ∉ Z ∧ k ≠ t) ∧ edge v W j k

omit [Fintype G] [DecidableEq G] in
/-- A source label only needs to cover the active floor at t. -/
theorem Cut.move_from (c : Cut v C U W Z R t b)
    (hclear : Quartet.Clear (ExteriorEdge v W Z t))
    (hsource : ∀ r ∉ Z, r ≠ t → (∀ j, j ≠ t → v j (b r) ≤ v j (b j)) →
      ∀ g ∈ C, v t g ≤ v t (b r))
    (hi : i ∉ Z) (hit : i ≠ t) : ∃ d, Move v C U W R t i b d := by
  classical
  let O (j : I) := j ∉ Z ∧ j ≠ t
  let E := ExteriorEdge v W Z t
  obtain ⟨r, hsrc, path⟩ := Quartet.source_path hclear i
  have hro : O r := by
    have hkeep (x : I) (p : Quartet.Walk E r x) : O x → O r := by
      induction p with
      | refl => exact id
      | tail _ e ih => exact fun _ => ih e.1
    exact hkeep _ path ⟨hi, hit⟩
  have hr := c.old _ hro.1 hro.2
  have hfirst (j : I) (hjt : j ≠ t) : v j (b r) ≤ v j (b j) := by
    by_cases hj : j ∈ Z
    · obtain ⟨g, hg, hlt⟩ := c.reject j hj r hro.1 hro.2
      exact hlt.le.trans (c.paid j hjt g hg)
    · have hle : value v j (W r) ≤ value v j (W j) :=
        le_of_not_gt (fun ht => hsrc j ⟨⟨hj, hjt⟩, hro, ht⟩)
      simpa [value, hr, c.old j hj hjt] using hle
  obtain ⟨p, hp⟩ := Quartet.route hclear path
  have pfix (j : I) (hj : ¬O j) : p j = j :=
    (hp.loose j (fun he => hj (he.symm ▸ (show O i from ⟨hi, hit⟩)))).resolve_right
      (fun h => hj h.1)
  let σ := (Equiv.swap i t).trans p
  have hsi : σ i = t := by
    have hpt := pfix t (fun h => h.2 rfl)
    simp [σ, hpt]
  have hst : σ t = r := by simp [σ, hp.endslot]
  have hfix (j : I) (hj : j ∈ Z) : σ j = j := by
    have hji : j ≠ i := fun he => hi (he ▸ hj)
    have hjt : j ≠ t := fun he => c.outside (he ▸ hj)
    simp [σ, Equiv.swap_apply_of_ne_of_ne hji hjt, pfix j (fun h => h.1 hj)]
  have hperm (j : I) : σ j ∈ R ↔ j ∈ R := by
    constructor
    · intro hm
      have he : σ j = j := σ.injective (hfix _ (c.inner hm))
      rwa [he] at hm
    · intro hm
      rwa [hfix _ (c.inner hm)]
  let d := fun j => b (σ j)
  have hgoods (j : I) (hji : j ≠ i) : σ j ≠ t :=
    fun he => hji (σ.injective (he.trans hsi.symm))
  have hgain (j : I) (hji : j ≠ i) (hjt : j ≠ t) : v j (b j) ≤ v j (d j) := by
    have he : d j = b (p j) := by simp [d, σ, Equiv.swap_apply_of_ne_of_ne hji hjt]
    rw [he]
    rcases hp.loose j hji with hfix' | hstrict'
    · rw [hfix']
    · obtain ⟨hj, hq, hlt⟩ := hstrict'
      unfold edge at hlt
      simpa [c.old j hj.1 hj.2, c.old (p j) hq.1 hq.2, value] using hlt.le
  have hdt : d t = b r := congrArg b hst
  refine ⟨d, ⟨⟨c.low, c.two, fun hr => hi (c.inner hr), ?_, ?_, ?_, ?_⟩,
    hgain, by rw [hdt]; exact hfirst, ⟨r, by rwa [hdt]⟩⟩⟩
  · intro g
    rw [c.image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hn : σ.symm j ≠ i := by
        intro he
        apply hj
        rw [← hsi, ← he, σ.apply_symm_apply]
      exact ⟨σ.symm j, hn, by simp [d]⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨σ j, hgoods j hj, rfl⟩
  · exact fun j k hj hk he => σ.injective (c.inj _ _ (hgoods j hj) (hgoods k hk) he)
  · exact fun j hj => (c.active _ (hgoods j hj)).trans (hperm j)
  · intro j hji g hg
    by_cases hjt : j = t
    · subst j
      rw [hdt]
      exact hsource r hro.1 hro.2 hfirst g hg
    · exact (c.paid j hjt g hg).trans (hgain j hji hjt)

/-- The capped selector supplies exterior acyclicity and the buyer of
each source by the physical bare-source exclusion. -/
theorem Cut.move (c : Cut v C U W Z R t b) (a : Selected v C U P W)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (hi : i ∉ Z) (hit : i ≠ t) : ∃ d, Move v C U W R t i b d := by
  classical
  apply c.move_from _ _ hi hit
  · intro S hS
    obtain ⟨s, hs, hfree⟩ := a.clear S hS
    exact ⟨s, hs, fun j hj he => hfree _ hj he.2.2⟩
  · intro r hrz hrt hfirst g hg
    have hro : r ∉ Z ∧ r ≠ t := ⟨hrz, hrt⟩
    have hr := c.old _ hrz hrt
    have hstrict : value v t (W t) < v t (b r) := by
      obtain ⟨j, hj⟩ := bare_wanted a.paid hv h8 no no4 hr
      unfold edge at hj
      rw [hr] at hj
      have hlt : value v j (W j) < v j (b r) := by simpa [value] using hj
      by_cases he : j = t
      · rwa [he] at hlt
      by_cases hz : j ∈ Z
      · obtain ⟨g, hg, hl⟩ := c.reject j hz r hro.1 hro.2
        exact ((a.paid.paid j g hg).not_gt (hlt.trans hl)).elim
      · have hl : v j (b j) < v j (b r) := by simpa [c.old j hz he, value] using hlt
        exact ((hfirst j he).not_gt hl).elim
    exact (a.paid.paid t g hg).trans hstrict.le

omit [Fintype G] in
/-- In the static marked case a single provisional low pair paying the
floor at t replaces any acyclicity or optimality involving active rows. -/
theorem Cut.move_provisional (c : Cut v C U W Z R t b)
    (hv : ∀ i g, 0 ≤ v i g) (h6 : U.card = 6)
    (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (hclear : Quartet.Clear (ExteriorEdge v W Z t))
    (hQ : Q ⊆ U) (hsize : Q.card = 2) (hpay : ∀ g ∈ C, v t g ≤ value v t Q)
    (hi : i ∉ Z) (hit : i ≠ t) : ∃ d, Move v C U W R t i b d := by
  classical
  apply c.move_from hclear _ hi hit
  intro r hrz hrt hfirst g hg
  apply (hpay g hg).trans
  apply le_of_not_gt
  intro hgt
  exact no4 (c.toBase.promote_pair hv h6 hrt (fun h => hrz (c.inner h))
    hQ hsize hpay hfirst hgt.le)

#print axioms Cut.move_provisional
#print axioms bare_wanted
#print axioms Cut.move
end EFXNPlusFive.TwoFlexibleReduction
