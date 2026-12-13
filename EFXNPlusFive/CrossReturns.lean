import EFXNPlusFive.CrossStock

/-!
# Two-pair returns and actual paths into the old seats

The two new pairs need only be disjoint and avoid U. The complement
then contains U, so it is a genuinely qualified quartet. Keep all old
singletons and follow an actual permutation of the occupied rows.
-/

namespace EFXNPlusFive.FreeHole
open Finset Quartet

variable {I G : Type*} {v : I → G → ℝ} {C U D J K L : Finset G} {P E Z : Finset I}
  {s t r e p q i j : I} {N W B X : I → Finset G} {f : I → G} {d x y b : G}
  [DecidableEq G] [DecidableEq I] [Fintype I]

theorem Chosen.return_pairs (n : Chosen v C W s P N) (h8 : C.card = 8)
    (hv : ∀ i g, 0 ≤ v i g) (hU : U ⊆ C)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ value v i U)
    (hp : ∀ i ∈ P, (X i).card = 2 ∧ X i ⊆ C \ U)
    (hd : (↑P : Set I).PairwiseDisjoint X) (hsame : ∀ i ∉ P, X i = N i)
    (σ : Equiv.Perm I) (hs : σ s = s)
    (gain : Improves v s N (fun i => X (σ i))) : False := by
  let V := C \ P.biUnion X
  have hxc (i : I) (hi : i ∈ P) : X i ⊆ C := (hp i hi).2.trans sdiff_subset
  have hvc : V.card = 4 := by
    unfold V
    rw [card_sdiff_of_subset (biUnion_subset_iff_forall_subset.mpr hxc),
      card_biUnion hd, sum_eq_card_nsmul (b := 2) (fun i hi => (hp i hi).1), n.two, h8]
    rfl
  have huv : U ⊆ V := by
    intro g hg
    refine mem_sdiff.mpr ⟨hU hg, ?_⟩
    intro h
    obtain ⟨i, hi, hgi⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp ((hp _ hi).2 hgi)).2 hg
  let A (i : I) := if i = s then V else X i
  have hAs : A s = V := ite_eq_left rfl
  have hAo (i : I) (hi : i ≠ s) : A i = X i := ite_eq_right hi
  have hAp (i : I) (hi : i ∈ P) : A i = X i := hAo i (fun h => n.hole (h ▸ hi))
  have hAn (i : I) (hi : i ≠ s) (hn : i ∉ P) : A i = N i :=
    (hAo _ hi).trans (hsame _ hn)
  have hbare (i : I) (hi : i ≠ s) (hn : i ∉ P) : ∃ g, g ∉ C ∧ A i = {g} := by
    rw [hAn _ hi hn]
    exact n.bare _ hi hn
  have hcover (g : G) : ∃ i, g ∈ A i := by
    by_cases hc : g ∈ C
    · by_cases hm : g ∈ P.biUnion X
      · obtain ⟨i, hi, hgi⟩ := mem_biUnion.mp hm
        exact ⟨i, by rwa [hAp _ hi]⟩
      · exact ⟨s, by rw [hAs]; exact mem_sdiff.mpr ⟨hc, hm⟩⟩
    obtain ⟨i, hi⟩ := n.cover g
    have his : i ≠ s := fun h => hc (n.quartet.2 (h ▸ hi))
    have hip : i ∉ P := fun h => hc ((n.pair _ h).2 hi)
    exact ⟨i, by rwa [hAn _ his hip]⟩
  have hon (i : I) (g : G) (hi : g ∈ A i) (hc : g ∈ C) (his : i ≠ s) : i ∈ P := by
    by_contra hn
    obtain ⟨x, hx, h⟩ := hbare i his hn
    rw [h, mem_singleton] at hi
    exact hx (hi ▸ hc)
  have hoff (i : I) (g : G) (hi : g ∈ A i) (hc : g ∉ C) : g ∈ N i := by
    have his : i ≠ s := by
      rintro rfl; rw [hAs] at hi; exact hc (mem_sdiff.mp hi).1
    have hip : i ∉ P := fun h => hc (hxc _ h (by rwa [← hAp i h]))
    rwa [hAn _ his hip] at hi
  have ha (i : I) (g : G) (hi : g ∈ A i) (hc : g ∈ C) (his : i ≠ s) : g ∉ A s := by
    have hip := hon i g hi hc his
    rw [hAp _ hip] at hi
    rw [hAs]
    exact fun h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i, hip, hi⟩)
  have huniq (i j : I) (g : G) (hi : g ∈ A i) (hj : g ∈ A j) : i = j := by
    by_cases hc : g ∈ C
    · by_cases his : i = s
      · subst i
        exact by_contra (fun h => ha _ _ hj hc (Ne.symm h) hi)
      by_cases hjs : j = s
      · subst j; exact (ha i g hi hc his hj).elim
      have hip := hon i g hi hc his
      have hjp := hon j g hj hc hjs
      rw [hAp _ hip] at hi
      rw [hAp _ hjp] at hj
      exact by_contra (fun h => disjoint_left.mp (hd hip hjp h) hi hj)
    exact n.unique _ _ _ (hoff _ _ hi hc) (hoff _ _ hj hc)
  have xoff (i : I) (hi : i ≠ s) : A (σ i) = X (σ i) :=
    hAo _ (fun h => hi (σ.injective (h.trans hs.symm)))
  have hn : Qualified v C W s (P.map σ.symm.toEmbedding) (fun i => A (σ i)) := by
    refine ⟨⟨by rw [card_map, n.two], ?_, ?_, ?_, ?_, ?_,
      fun _ _ _ h₁ h₂ => σ.injective (huniq _ _ _ h₁ h₂)⟩, ?_, ?_⟩
    · rw [mapped_mem, hs]; exact n.hole
    · rw [hs, hAs]; exact ⟨hvc, sdiff_subset⟩
    · intro i hi
      have hi' := (mapped_mem σ P i).1 hi
      change (A (σ i)).card = 2 ∧ A (σ i) ⊆ C
      rw [hAp _ hi']
      exact ⟨(hp _ hi').1, hxc _ hi'⟩
    · intro i hi hn
      exact hbare _ (fun h => hi (σ.injective (h.trans hs.symm))) (fun h =>
        hn ((mapped_mem σ P i).2 h))
    · intro g
      obtain ⟨j, hj⟩ := hcover g
      exact ⟨σ.symm j, by simpa using hj⟩
    · obtain ⟨j, hj⟩ := hw
      refine ⟨j, ?_⟩
      rw [hs, hAs]
      exact fun g hg => (hj _ hg).trans (value_mono_of_nonnegative v hv j huv)
    · intro i hi
      rw [xoff i hi]; exact (n.floor i hi).trans (gain.1 i hi)
  obtain ⟨i, hi, hlt⟩ := gain.2
  exact n.no_improve hn (fun j hj => by simpa only [xoff j hj] using gain.1 j hj) hi
    (by simpa only [xoff i hi] using hlt)

theorem Chosen.own (n : Chosen v C W s P N) (h8 : C.card = 8)
    (hv : ∀ i g, 0 ≤ v i g) (hU : U ⊆ N s) (hd : d ∈ N s) (hdu : d ∉ U)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ value v i U)
    (hq : q ∈ P) (path : Walk (edge v s N) q i)
    (hJ : J ⊆ insert d (N q)) (h2 : J.card = 2) : value v i J ≤ value v i (N i) := by
  by_contra hn
  have hqs : q ≠ s := fun h => n.hole (h ▸ hq)
  have his : i ≠ s := by
    rcases path.cases_tail with he | ⟨_, _, h⟩
    · exact he ▸ hqs
    · exact h.2.1
  obtain ⟨σ, hσ⟩ := route n.clear path
  have hs : σ s = s := (hσ.loose s (Ne.symm his)).resolve_right (fun h => h.1 rfl)
  let X (j : I) := if j = q then J else N j
  have xq : X q = J := ite_eq_left rfl
  have xo (j : I) (hj : j ≠ q) : X j = N j := ite_eq_right hj
  have hnq (j : I) (hj : j ∈ P) : j ≠ s := fun h => n.hole (h ▸ hj)
  have sub (j : I) (hj : j ∈ P) : N j ⊆ C \ U := by
    intro x hx
    exact mem_sdiff.mpr ⟨(n.pair _ hj).2 hx, fun h =>
      hnq j hj (n.unique _ _ _ hx (hU h))⟩
  have sep (j : I) (hj : j ∈ P) (hjq : j ≠ q) : Disjoint J (N j) := by
    apply disjoint_left.mpr
    intro x hx hxj
    rcases mem_insert.mp (hJ hx) with h | h
    · subst x; exact hnq _ hj (n.unique _ _ _ hxj hd)
    · exact hjq (n.unique _ _ _ hxj h)
  have hgt : value v i (N i) < value v i (X (σ i)) := by
    rw [hσ.endslot, xq]; exact lt_of_not_ge hn
  apply n.return_pairs (X := X) h8 hv (hU.trans n.quartet.2) hw _ _ _ σ hs
  · refine ⟨?_, i, his, hgt⟩
    intro j _
    by_cases hji : j = i
    · subst j; exact hgt.le
    have hne : σ j ≠ q := fun h => hji (σ.injective (h.trans hσ.endslot.symm))
    change value v j (N j) ≤ value v j (X (σ j))
    rw [xo _ hne]
    rcases hσ.loose j hji with h | h
    · rw [h]
    · exact h.2.2.le
  · intro j hj
    by_cases he : j = q
    · subst j; rw [xq]
      exact ⟨h2, hJ.trans (insert_subset (mem_sdiff.mpr ⟨n.quartet.2 hd, hdu⟩) (sub _ hq))⟩
    rw [xo _ he]
    exact ⟨(n.pair _ hj).1, sub _ hj⟩
  · intro j hj k hk hjk
    change Disjoint (X j) (X k)
    by_cases h : j = q
    · subst j; rw [xq, xo _ (Ne.symm hjk)]; exact sep _ hk (Ne.symm hjk)
    rw [xo _ h]
    by_cases he : k = q
    · subst k; rw [xq]; exact (sep _ hj h).symm
    rw [xo _ he]
    exact n.active.disjoint P hj hk hjk
  · exact fun j hj => xo _ (fun h => hj (h.symm ▸ hq))


theorem Chosen.both (n : Chosen v C W s P N) (h8 : C.card = 8)
    (hv : ∀ i g, 0 ≤ v i g) (hU : U ⊆ C)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ value v i U)
    (hP : P = {p,q}) (hpq : p ≠ q)
    (path : Walk (edge v s N) p i) (other : Walk (edge v s N) q j)
    (sep : ¬ Walk (edge v s N) q i)
    (hJ : J ⊆ C \ U) (h2 : J.card = 2) (hK : K ⊆ C \ U) (hK2 : K.card = 2)
    (hdis : Disjoint J K) (hi : value v i (N i) < value v i J)
    (hj : value v j (N j) < value v j K) : False := by
  have hp : p ∈ P := by rw [hP]; simp
  have hq : q ∈ P := by rw [hP]; simp
  have his : i ≠ s := by
    rcases path.cases_tail with he | ⟨_, _, h⟩
    · exact fun h => n.hole ((he.symm.trans h) ▸ hp)
    · exact h.2.1
  have hjs : j ≠ s := by
    rcases other.cases_tail with he | ⟨_, _, h⟩
    · exact fun h => n.hole ((he.symm.trans h) ▸ hq)
    · exact h.2.1
  obtain ⟨σ, hσi, hσj, hσ⟩ := join_routes n.clear path other sep
  have hs : σ s = s := (hσ s (Ne.symm his) (Ne.symm hjs)).resolve_right (fun h => h.1 rfl)
  let X (l : I) := if l = p then J else if l = q then K else N l
  have xp : X p = J := ite_eq_left rfl
  have xq : X q = K := by simp [X, Ne.symm hpq]
  have xo (l : I) (hlp : l ≠ p) (hlq : l ≠ q) : X l = N l := by simp [X, hlp, hlq]
  have hgt : value v i (N i) < value v i (X (σ i)) := by rwa [hσi, xp]
  apply n.return_pairs (X := X) h8 hv hU hw _ _ _ σ hs
  · refine ⟨?_, i, his, hgt⟩
    intro l _
    change value v l (N l) ≤ value v l (X (σ l))
    by_cases hli : l = i
    · subst l; exact hgt.le
    by_cases hlj : l = j
    · subst l; rw [hσj, xq]; exact hj.le
    rw [xo _ (fun he => hli (σ.injective (he.trans hσi.symm)))
      (fun he => hlj (σ.injective (he.trans hσj.symm)))]
    rcases hσ l hli hlj with h | h
    · rw [h]
    · exact h.2.2.le
  · intro l hl
    rw [hP, mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · rw [xp]; exact ⟨h2, hJ⟩
    · rw [xq]; exact ⟨hK2, hK⟩
  · intro l hl m hm hlm
    change Disjoint (X l) (X m)
    change l ∈ P at hl
    change m ∈ P at hm
    rw [hP, mem_insert, mem_singleton] at hl hm
    rcases hl with rfl | rfl <;> rcases hm with rfl | rfl
    · exact (hlm rfl).elim
    · rw [xp, xq]; exact hdis
    · rw [xp, xq]; exact hdis.symm
    · exact (hlm rfl).elim
  · exact fun l hl => xo _ (fun he => hl (he.symm ▸ hp)) (fun he => hl (he.symm ▸ hq))

#print axioms Chosen.both

#print axioms Chosen.return_pairs
#print axioms Chosen.own
end EFXNPlusFive.FreeHole
