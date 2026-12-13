import EFXNPlusFive.CrossFreight

/-!
# A common reserve for every exterior target

The cheapest singleton (at w) whose only possible strict old buyer
in the exterior is w can be paid on a path to any exterior target.
The final receipt can be any physical packet from C. The other
exterior labels keep their actual pre-creation price or improve.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J L D S : Finset G} {P E Z X Y : Finset I}
  {s t r e p q i j α w : I} {N W B R A : I → Finset G} {f : I → G} {k z d x y b l m : G}
  [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]

def Sole (v : I → G → ℝ) (X : Finset I) (N : I → Finset G) (w : I) (z : G) : Prop :=
  ∀ i ∉ X, i ≠ w → v i z ≤ value v i (N i)

structure Tender (v : I → G → ℝ) (X : Finset I) (S : Finset G)
    (N : I → Finset G) (w : I) (k : G) : Prop where
  bare : k ∈ S
  sole : Sole v X N w k
  least : ∀ z ∈ S, Sole v X N w z → v w k ≤ v w z

omit [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G] in
theorem tender_of_sole (hz : z ∈ S) (h : Sole v X N w z) :
    ∃ k, Tender v X S N w k := by
  classical
  obtain ⟨k, hk, hm⟩ := exists_min_image (S.filter (Sole v X N w)) (v w)
    ⟨z, mem_filter.mpr ⟨hz, h⟩⟩
  exact ⟨k, (mem_filter.mp hk).1, (mem_filter.mp hk).2,
    fun _ he he' => hm _ (mem_filter.mpr ⟨he, he'⟩)⟩

theorem Corridor.tender (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (n : Inventory C s P N) (generic : ∀ i, Function.Injective (value v i))
    (clear : Quartet.Clear (edge v s N)) :
    ∃ k, Tender v X (outerS v C U X) N w k := by
  obtain ⟨R, u⟩ := a.splice
  obtain ⟨z, hz, hR⟩ := a.chamber.exterior u.toActive u.same a.root (a.pure_at a.root a.long)
  apply tender_of_sole hz
  intro i hi hiw
  simpa [hR, value] using a.sole u n generic clear hi hiw

def bidEdge (v : I → G → ℝ) (s : I) (N : I → Finset G) (X : Finset I)
    (w : I) (k : G) (i j : I) : Prop :=
  zoneEdge v s N X w i j ∧ v i k ≤ value v i (N j)

omit [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G] in
theorem bid_le : bidEdge v s N X w k ≤ edge v s N := fun _ _ h => zone_le _ _ h.1

theorem Corridor.bid (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (u : Tender v X (outerS v C U X) N w k)
    (clear : Quartet.Clear (edge v s N)) (hi : i ∉ X) :
    Walk (bidEdge v s N X w k) w i := by
  obtain ⟨j, hj, path⟩ := source_path (clear_sub clear
    (bid_le (X := X) (w := w) (k := k))) i
  have hjX : j ∉ X := by
    rcases path.cases_head with h | ⟨_, he, _⟩
    · exact h ▸ hi
    · exact he.1.1
  have hjw : j = w := by
    by_contra hn
    have no_other : ∀ r ∉ X, r ≠ w → value v r (N j) ≤ value v r (N r) := by
      intro r hr hrw
      apply le_of_not_gt
      intro hlt
      have hrs : r ≠ s := fun h => hr (h.symm ▸ a.chamber.hole)
      have hjs : j ≠ s := fun h => hjX (h.symm ▸ a.chamber.hole)
      exact hj r ⟨⟨hr, hjX, hn, hrs, hjs, hlt⟩, (u.sole r hr hrw).trans hlt.le⟩
    obtain ⟨_, j', hj', hNj⟩ := mem_lifted.mp (a.lift hjX hn)
    obtain ⟨hK, hE⟩ := mem_sdiff.mp hj'
    obtain ⟨z, hz, hB⟩ := a.chamber.exterior a.toActive (fun _ _ => rfl) (mem_sdiff.mp hK).2 hE
    have hN := hNj.trans hB
    have hs : Sole v X N w z := by
      intro r hr hrw
      simpa [hN, value] using no_other r hr hrw
    have hbuy : v w k ≤ value v w (N j) := by simpa [hN, value] using u.least z hz hs
    rcases (a.reach j hjX).cases_tail with he | ⟨r, _, hr⟩
    · exact hn he
    by_cases hrw : r = w
    · subst r; exact hj _ ⟨hr, hbuy⟩
    exact hr.2.2.2.2.2.not_ge (no_other r hr.1 hrw)
  rwa [hjw] at path

theorem Corridor.outer_label (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (hi : i ∉ X) (hiw : i ≠ w) :
    ∃ z ∈ outerS v C U X, N i = {z} := by
  obtain ⟨_, j, hj, he⟩ := mem_lifted.mp (a.lift hi hiw)
  obtain ⟨hK, hE⟩ := mem_sdiff.mp hj
  obtain ⟨z, hz, hB⟩ := a.chamber.exterior a.toActive (fun _ _ => rfl) (mem_sdiff.mp hK).2 hE
  exact ⟨z, hz, he.trans hB⟩

theorem Corridor.remit (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (n : Inventory C s P N) (hf : Floor v C s N)
    (hi : i ∉ X) (hD : D ⊆ C) (σ : Equiv.Perm I)
    (fix : ∀ j ∈ X, σ j = j) (hw : σ i = w) :
    Freight X (outerS v C U X) D (fun j => if j = i then D else N (σ j)) := by
  have out (j : I) (hj : j ∉ X) : σ j ∉ X := by
    intro h
    exact hj (σ.injective (fix _ h) ▸ h)
  have pure (j : I) (hj : j ∉ X) (hji : j ≠ i) :=
    a.outer_label (out j hj) (fun h => hji (σ.injective (h.trans hw.symm)))
  refine ⟨⟨i, hi, ite_eq_left rfl, fun j hj hji => ?_⟩, ?_, ?_⟩
  · simp only [ite_eq_right hji]
    exact pure j hj hji
  · intro g
    constructor
    · intro hg
      rcases mem_union.mp hg with h | h
      · obtain ⟨t, ht, htw, he⟩ := (a.old_stock n hf).mp h
        have hsj : σ.symm t ∉ X := fun hm => ht (by rw [← σ.apply_symm_apply t, fix _ hm]; exact hm)
        have hne : σ.symm t ≠ i := fun hh => htw (by rw [← hw, ← hh, σ.apply_symm_apply])
        exact ⟨σ.symm t, hsj, by rw [ite_eq_right hne, σ.apply_symm_apply, he]; exact mem_singleton_self _⟩
      · exact ⟨i, hi, by rwa [ite_eq_left rfl]⟩
    · rintro ⟨j, hj, hg⟩
      by_cases hji : j = i
      · rw [ite_eq_left hji] at hg; exact mem_union_right _ hg
      obtain ⟨x, hx, he⟩ := pure j hj hji
      rw [ite_eq_right hji, he, mem_singleton] at hg
      exact mem_union_left _ (hg.symm ▸ hx)
  · intro j hj r hr g h₁ h₂
    have sep (u : I) (hu : u ∉ X) (hun : u ≠ i) (hg : g ∈ N (σ u)) (hd : g ∈ D) : False := by
      obtain ⟨z, hz, he⟩ := pure u hu hun
      rw [he, mem_singleton] at hg
      exact (mem_outerS.mp hz).1 (hg ▸ hD hd)
    by_cases hji : j = i
    · rw [ite_eq_left hji] at h₁
      by_cases hri : r = i
      · exact hji.trans hri.symm
      rw [ite_eq_right hri] at h₂
      exact (sep _ hr hri h₂ h₁).elim
    rw [ite_eq_right hji] at h₁
    by_cases hri : r = i
    · rw [ite_eq_left hri] at h₂
      exact (sep _ hj hji h₁ h₂).elim
    rw [ite_eq_right hri] at h₂
    exact σ.injective (n.unique _ _ _ h₁ h₂)

theorem Corridor.at_target (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (n : Inventory C s P N) (hf : Floor v C s N)
    (u : Tender v X (outerS v C U X) N w k)
    (clear : Quartet.Clear (edge v s N)) (hi : i ∉ X) (hD : D ⊆ C) :
    ∃ A, Freight X (outerS v C U X) D A ∧ A i = D ∧
      ∀ j ∉ X, j ≠ i → value v j (N j) ≤ value v j (A j) ∧ v j k ≤ value v j (A j) := by
  obtain ⟨σ, hs⟩ := route (clear_sub clear bid_le) (a.bid u clear hi)
  have fix (j : I) (hj : j ∈ X) : σ j = j :=
    (hs.loose _ (fun h => hi (h ▸ hj))).resolve_right (fun h => h.1.1 hj)
  refine ⟨_, a.remit n hf hi hD σ fix hs.endslot, ite_eq_left rfl, ?_⟩
  intro j hj hji
  rw [ite_eq_right hji]
  rcases hs.loose j hji with he | he
  · rw [he]
    have hjw : j ≠ w := fun h => hji (σ.injective (he.trans (h.trans hs.endslot.symm)))
    exact ⟨le_rfl, u.sole _ hj hjw⟩
  exact ⟨he.1.2.2.2.2.2.le, he.2⟩

#print axioms Corridor.tender
#print axioms Corridor.at_target
end EFXNPlusFive.FreeHole
