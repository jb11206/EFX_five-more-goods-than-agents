import EFXNPlusFive.Core
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The one-pair exterior principle.  The selector only scores physical packets:
the distinguished slot's utility is the best price of a two-good head of
its triple.  All other slots keep their actual values.
-/
namespace EFXNPlusFive.Exterior

open Finset

variable {I G : Type*}

/-- A nonempty finite set closed under a map contains a nonempty subset
on which the map is onto.  We use this for strictly improving rotations. -/
private theorem closed_cycle (O : Finset I) (hne : O.Nonempty) (f : I → I)
    (hf : ∀ i ∈ O, f i ∈ O) :
    ∃ S : Finset I, S ⊆ O ∧ S.Nonempty ∧ ∀ i ∈ S, ∃ j ∈ S, f j = i := by
  classical
  let C := O.powerset.filter (fun S => S.Nonempty ∧ ∀ i ∈ S, f i ∈ S)
  have hoc : O ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl O), hne, hf⟩
  obtain ⟨S, hs, hmin⟩ := exists_min_image C Finset.card ⟨O, hoc⟩
  obtain ⟨hso, hne', hfs⟩ := mem_filter.mp hs
  have hsub : S.image f ⊆ S := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact hfs j hj
  have himg : S.image f ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans (mem_powerset.mp hso)),
      hne'.image f, ?_⟩
    intro i hi
    exact mem_image_of_mem f (hsub hi)
  have heq := eq_of_subset_of_card_le hsub (hmin _ himg)
  refine ⟨S, mem_powerset.mp hso, hne', ?_⟩
  intro i hi
  exact mem_image.mp (show i ∈ S.image f by rw [heq]; exact hi)

/-- With one slot per row, maximise total utility among permutations which
fix the complement of O and weakly improve every current price.  Some O slot
has no strict buyer in O: otherwise a finite rotation strictly improves. -/
theorem exists_source_perm [Fintype I] (O : Finset I) (hne : O.Nonempty)
    (u : I → I → ℝ) :
    ∃ σ : Equiv.Perm I, (∀ i ∉ O, σ i = i) ∧ (∀ i, u i i ≤ u i (σ i)) ∧
      ∃ s ∈ O, ∀ i ∈ O, u i s ≤ u i (σ i) := by
  classical
  let good (σ : Equiv.Perm I) := (∀ i ∉ O, σ i = i) ∧ ∀ i, u i i ≤ u i (σ i)
  let choices := univ.filter good
  have hnon : choices.Nonempty := by
    refine ⟨Equiv.refl I, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact ⟨fun _ _ => rfl, fun _ => le_rfl⟩
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image choices (fun p => ∑ i, u i (p i)) hnon
  obtain ⟨hfix, hgain⟩ := (mem_filter.mp hσ).2
  refine ⟨σ, hfix, hgain, ?_⟩
  by_contra hen
  have hw (j : I) : ∃ i : I, j ∈ O → i ∈ O ∧ u i (σ i) < u i (σ j) := by
    by_cases hj : j ∈ O
    · have hj' : σ j ∈ O := by
        by_contra h
        have heq : σ j = j := σ.injective (hfix _ h)
        rw [heq] at h
        exact h hj
      by_contra hn
      apply hen
      refine ⟨σ j, hj', fun i hi => le_of_not_gt (fun h => ?_)⟩
      exact hn ⟨i, fun _ => ⟨hi, h⟩⟩
    · exact ⟨j, fun h => (hj h).elim⟩
  let f (j : I) := Classical.choose (hw j)
  have hf (j : I) (hj : j ∈ O) :
      f j ∈ O ∧ u (f j) (σ (f j)) < u (f j) (σ j) :=
    Classical.choose_spec (hw j) hj
  obtain ⟨S, hso, hs, hpre⟩ := closed_cycle O hne f (fun j hj => (hf j hj).1)
  let g (i : I) := if hi : i ∈ S then Classical.choose (hpre i hi) else i
  have g_on (i : I) (hi : i ∈ S) : g i ∈ S ∧ f (g i) = i := by
    simp only [g, dite_eq_left hi]
    exact Classical.choose_spec (hpre i hi)
  have g_off (i : I) (hi : i ∉ S) : g i = i := dite_eq_right hi
  have ginj : Function.Injective g := by
    intro i j hij
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · exact (g_on i hi).2.symm.trans ((congrArg f hij).trans (g_on j hj).2)
      · exact (hj ((hij.trans (g_off j hj)) ▸ (g_on i hi).1)).elim
    · by_cases hj : j ∈ S
      · exact (hi ((hij.symm.trans (g_off i hi)) ▸ (g_on j hj).1)).elim
      · exact (g_off i hi).symm.trans (hij.trans (g_off j hj))
  let τ : Equiv.Perm I :=
    (Equiv.ofBijective g ⟨ginj, Finite.injective_iff_surjective.mp ginj⟩).trans σ
  have improve (i : I) (hi : i ∈ S) : u i (σ i) < u i (τ i) := by
    have h := (hf (g i) (hso (g_on i hi).1)).2
    rw [(g_on i hi).2] at h
    exact h
  have same (i : I) (hi : i ∉ S) : τ i = σ i := congrArg σ (g_off i hi)
  have imp (i : I) : u i (σ i) ≤ u i (τ i) := by
    by_cases hi : i ∈ S
    · exact (improve i hi).le
    · rw [same i hi]
  have hτ : τ ∈ choices := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, fun i => (hgain i).trans (imp i)⟩
    intro i hi
    exact (same i (fun h => hi (hso h))).trans (hfix i hi)
  obtain ⟨k, hk⟩ := hs
  exact (not_lt_of_ge (hmax τ hτ))
    (Finset.sum_lt_sum (fun i _ => imp i) ⟨k, mem_univ _, improve k hk⟩)


variable [DecidableEq G]

/-- Move precisely z to slot s.  In particular, if s is z's original
slot then its old packet is unchanged. -/
private noncomputable def rehome (Q : I → Finset G) (s : I) (z : G)
    (j : I) : Finset G := by
  classical
  exact if j = s then insert z (Q j) else (Q j).erase z

private theorem rehome_z (Q : I → Finset G) (s : I) (z : G) (j : I) :
    z ∈ rehome Q s z j ↔ j = s := by
  classical
  by_cases hj : j = s <;> simp [rehome, hj]

private theorem rehome_other (Q : I → Finset G) (s : I) (z g : G)
    (j : I) (hg : g ≠ z) : g ∈ rehome Q s z j ↔ g ∈ Q j := by
  classical
  by_cases hj : j = s <;> simp [rehome, hj, hg]

omit [DecidableEq G] in
private theorem value_mono (v : I → G → ℝ) (hpos : ∀ i g, 0 ≤ v i g)
    (i : I) {A B : Finset G} (hs : A ⊆ B) : value v i A ≤ value v i B :=
  Finset.sum_le_sum_of_subset_of_nonneg hs (fun g _ _ => hpos i g)

/-- Two distinct physical deletions from a triple leave a single atom,
irrespective of whether either of the deleted items had positive value. -/
private theorem double_head (v : I → G → ℝ) (F : I → ℝ)
    (T : Finset G) (ht : T.card = 3) (hfloor : ∀ i z, z ∈ T → v i z ≤ F i)
    (i : I) {z g : G} (hz : z ∈ T) (hg : g ∈ T.erase z) :
    value v i ((T.erase z).erase g) ≤ F i := by
  have hc : ((T.erase z).erase g).card = 1 := by
    rw [card_erase_of_mem hg, card_erase_of_mem hz, ht]
  obtain ⟨a, ha⟩ := card_eq_one.mp hc
  have ha' : a ∈ T := by
    have hmem : a ∈ (T.erase z).erase g := by rw [ha]; exact mem_singleton_self a
    exact (mem_erase.mp (mem_erase.mp hmem).2).2
  rw [ha]
  simpa only [value, sum_singleton] using hfloor i a ha'

/-- Exterior completion in terms of the physical initial seating.
The complement of O already has the interior witness, paid singleton
seats and padded top tickets.  O has its paid singletons and, at r,
the entire triple with at least one funded head. No optimality or
existence of an EFX allocation is assumed. -/
theorem one_pair_exterior [Fintype I] [Fintype G]
    (v : I → G → ℝ) (hpos : ∀ i g, 0 ≤ v i g)
    (F : I → ℝ) (O : Finset I) (r : I) (hr : r ∈ O) (Q : I → Finset G)
    (hcover : ∀ g, ∃ i, g ∈ Q i)
    (huniq : ∀ i j g, g ∈ Q i → g ∈ Q j → i = j)
    (htriple : (Q r).card = 3)
    (hbare : ∀ j ∈ O, j ≠ r → (Q j).card = 1)
    (hpaid : ∀ i, i ≠ r → F i ≤ value v i (Q i))
    (hwit : ∃ g ∈ Q r, F r ≤ value v r ((Q r).erase g))
    (hatom : ∀ i g, g ∈ Q r → v i g ≤ F i)
    (hfixed : ∀ i j, j ≠ r → ∀ g ∈ Q j, value v i ((Q j).erase g) ≤ F i)
    (hcheap : ∀ i ∉ O, ∀ j ∈ O, j ≠ r → value v i (Q j) ≤ F i)
    (hheads : ∀ i ∉ O, ∀ g ∈ Q r, value v i ((Q r).erase g) ≤ F i) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  classical
  obtain ⟨g₀, hg₀, h₀⟩ := hwit
  have hbest (i : I) : ∃ z ∈ Q r,
      ∀ g ∈ Q r, value v i ((Q r).erase g) ≤ value v i ((Q r).erase z) :=
    exists_max_image (Q r) (fun g => value v i ((Q r).erase g)) ⟨g₀, hg₀⟩
  let best (i : I) := Classical.choose (hbest i)
  have bestIn (i : I) : best i ∈ Q r := (Classical.choose_spec (hbest i)).1
  have bestMax (i : I) : ∀ g ∈ Q r,
      value v i ((Q r).erase g) ≤ value v i ((Q r).erase (best i)) :=
    (Classical.choose_spec (hbest i)).2
  let u (i j : I) := if j = r then value v i ((Q r).erase (best i)) else value v i (Q j)
  obtain ⟨σ, _, hgain, s, hs, hsrc⟩ := exists_source_perm O ⟨r, hr⟩ u
  let W (i : I) := u i (σ i)
  have priced (i : I) : F i ≤ W i := by
    refine le_trans ?_ (hgain i)
    by_cases hi : i = r
    · subst i
      simpa only [u, ite_eq_left rfl] using h₀.trans (bestMax r g₀ hg₀)
    · simpa only [u, ite_eq_right hi] using hpaid i hi
  have paidSource (i : I) : u i s ≤ W i := by
    by_cases hi : i ∈ O
    · exact hsrc i hi
    refine le_trans ?_ (priced i)
    by_cases h : s = r
    · simpa only [u, ite_eq_left h] using hheads i hi (best i) (bestIn i)
    · simpa only [u, ite_eq_right h] using hcheap i hi s hs h
  -- Determine the spare from the preference of the actual receiving row.
  let z := best (σ.symm r)
  have hz : z ∈ Q r := bestIn _
  have notZ (j : I) (hj : j ≠ r) : z ∉ Q j := fun h => hj (huniq j r z h hz)
  let B (i : I) := rehome Q s z (σ i)
  have newPaid (i : I) : W i ≤ value v i (B i) := by
    by_cases hi : σ i = r
    · have hzi : z = best i := by simp [z, ← hi]
      have hW : W i = value v i ((Q r).erase z) := by simp [W, u, hi, hzi]
      rw [hW]
      apply value_mono v hpos
      intro g hg
      apply (rehome_other Q s z g (σ i) (mem_erase.mp hg).1).mpr
      rw [hi]
      exact (mem_erase.mp hg).2
    · have hW : W i = value v i (Q (σ i)) := ite_eq_right hi
      rw [hW]
      apply value_mono v hpos
      intro g hg
      have hgz : g ≠ z := fun he => notZ _ hi (he ▸ hg)
      exact (rehome_other Q s z g (σ i) hgz).mpr hg
  have headBound (i j : I) (g : G) (hg : g ∈ rehome Q s z j) :
      value v i ((rehome Q s z j).erase g) ≤ W i := by
    by_cases hj : j = r
    · subst j
      by_cases h : r = s
      · have heq : rehome Q s z r = Q r := by
          simp only [rehome, ite_eq_left h, insert_eq_of_mem hz]
        rw [heq] at hg ⊢
        have hu : value v i ((Q r).erase (best i)) ≤ W i := by
          simpa only [u, ite_eq_left h.symm] using paidSource i
        exact (bestMax i g hg).trans hu
      · have heq : rehome Q s z r = (Q r).erase z := ite_eq_right h
        rw [heq] at hg ⊢
        exact (double_head v F (Q r) htriple hatom i hz hg).trans (priced i)
    by_cases h : j = s
    · subst j
      have heq : rehome Q s z s = insert z (Q s) := ite_eq_left rfl
      rw [heq] at hg ⊢
      by_cases hgz : g = z
      · subst g
        rw [erase_insert (notZ s hj)]
        simpa only [u, ite_eq_right hj] using paidSource i
      · have hgq := (mem_insert.mp hg).resolve_left hgz
        obtain ⟨a, ha⟩ := card_eq_one.mp (hbare s hs hj)
        have hag : g = a := mem_singleton.mp (ha ▸ hgq)
        subst a
        rw [erase_insert_of_ne (Ne.symm hgz), ha, erase_singleton]
        simpa [value] using (hatom i z hz).trans (priced i)
    · have heq : rehome Q s z j = Q j := by
        simp only [rehome, ite_eq_right h, erase_eq_of_notMem (notZ j hj)]
      rw [heq] at hg ⊢
      exact (hfixed i j hj g hg).trans (priced i)
  apply exists_efx_of_bundles v B
  · intro g
    by_cases hg : g = z
    · subst g
      exact ⟨σ.symm s, (rehome_z Q s z _).mpr (σ.apply_symm_apply s)⟩
    obtain ⟨j, hj⟩ := hcover g
    refine ⟨σ.symm j, (rehome_other Q s z g _ hg).mpr ?_⟩
    rw [σ.apply_symm_apply]
    exact hj
  · intro i j g hi hj
    apply σ.injective
    by_cases hg : g = z
    · subst g
      exact ((rehome_z Q s z _).mp hi).trans ((rehome_z Q s z _).mp hj).symm
    · exact huniq _ _ g ((rehome_other Q s z g _ hg).mp hi)
        ((rehome_other Q s z g _ hg).mp hj)
  · intro i j g hg
    exact (headBound i (σ j) g hg).trans (newPaid i)

#print axioms exists_source_perm
#print axioms one_pair_exterior
end EFXNPlusFive.Exterior
