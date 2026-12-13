import EFXNPlusFive.CrossChamber

/-!
# Choose an actual first pure label without path splicing

Hold fixed the chamber and the terminal pair. Maximise the other
exterior singleton prices, with no price floor at the entry w.
Every moved row is a descendant of w in the old strict graph.
Consequently an old rival for the label now at w could not have
moved: it would make a cycle. Optimality forbids an unmoved rival.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J L : Finset G} {P E Z X Y : Finset I}
  {s t r e p q i j α w : I} {N W B R A : I → Finset G} {f : I → G} {z d x y b l m : G}
  [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]

omit [Fintype G] [DecidableEq G] in
theorem maximise_off (v : I → G → ℝ) (T : Finset I) (w : I) (hw : w ∈ T)
    (B : I → Finset G) :
    ∃ σ : Equiv.Perm I, (∀ i ∉ T, σ i = i) ∧
      (∀ i, i ≠ w → value v i (B i) ≤ value v i (B (σ i))) ∧
      (∀ i ∈ T, i ≠ w → value v i (B (σ w)) ≤ value v i (B (σ i))) := by
  classical
  let all := univ.filter fun σ : Equiv.Perm I =>
    (∀ i ∉ T, σ i = i) ∧ ∀ i, i ≠ w → value v i (B i) ≤ value v i (B (σ i))
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image all
    (fun σ => ∑ i ∈ T.erase w, value v i (B (σ i)))
    ⟨Equiv.refl I, mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl, fun _ _ => le_rfl⟩⟩
  obtain ⟨fix, more⟩ := (mem_filter.mp hσ).2
  refine ⟨σ, fix, more, ?_⟩
  intro i hi hiw
  by_contra hn
  let τ := (Equiv.swap i w).trans σ
  have hlt : value v i (B (σ i)) < value v i (B (τ i)) := by
    simpa [τ] using lt_of_not_ge hn
  have gain (k : I) (hk : k ≠ w) : value v k (B (σ k)) ≤ value v k (B (τ k)) := by
    by_cases hki : k = i
    · subst k; exact hlt.le
    simp [τ, Equiv.swap_apply_of_ne_of_ne hki hk]
  have ht : τ ∈ all := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, fun k hk => (more k hk).trans (gain k hk)⟩
    intro k hk
    have hki : k ≠ i := fun h => hk (h.symm ▸ hi)
    have hkw : k ≠ w := fun h => hk (h.symm ▸ hw)
    simpa [τ, Equiv.swap_apply_of_ne_of_ne hki hkw] using fix k hk
  exact (hmax τ ht).not_gt (sum_lt_sum (fun k hk => gain k (mem_erase.mp hk).1)
    ⟨i, mem_erase.mpr ⟨hiw, hi⟩, hlt⟩)

/-- A new physical placement with the same chamber and current pair,
and all exterior prices except the entry at least their previous levels. -/
structure Splice (v : I → G → ℝ) (C : Finset G) (E X : Finset I) (e w : I)
    (B R : I → Finset G) : Prop extends Active C E R where
  same : ∀ i ∈ X, R i = B i
  pair : R e = B e
  more : ∀ i, i ≠ w → value v i (B i) ≤ value v i (R i)
  max : ∀ i ∉ X, i ≠ w → i ≠ e → value v i (R w) ≤ value v i (R i)

theorem Corridor.pure_at (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (hi : i ∉ X) (hie : i ≠ e) : i ∉ E :=
  fun h => hie (a.third h (fun he => hi (he.symm ▸ a.chamber.hole))
    (fun he => hi (he.symm ▸ a.chamber.triple)))

theorem Corridor.splice (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w) :
    ∃ R, Splice v C E X e w B R := by
  let T := (univ \ X).erase e
  have hw : w ∈ T := mem_erase.mpr ⟨a.long, mem_sdiff.mpr ⟨mem_univ _, a.root⟩⟩
  obtain ⟨σ, fix, more, hmax⟩ := maximise_off v T w hw B
  have onE (i : I) (hi : i ∈ E) : σ i = i := by
    apply fix
    intro hm
    obtain ⟨hne, h⟩ := mem_erase.mp hm
    exact a.pure_at (mem_sdiff.mp h).2 hne hi
  refine ⟨fun i => B (σ i), ⟨a.three, ?_, ?_, ?_, ?_⟩, ?_, ?_, more, ?_⟩
  · intro i hi
    rw [onE i hi]
    exact a.inside i hi
  · intro i hi
    exact a.bare _ (fun h => hi ((σ.injective (onE _ h)).symm ▸ h))
  · intro g
    obtain ⟨i, hi⟩ := a.cover g
    exact ⟨σ.symm i, by simpa using hi⟩
  · intro i j g h₁ h₂
    exact σ.injective (a.unique _ _ _ h₁ h₂)
  · intro i hi
    exact congrArg B (fix i (fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 hi))
  · exact congrArg B (onE _ a.active_pair)
  · intro i hi hiw hie
    exact hmax i (mem_erase.mpr ⟨hie, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩) hiw

theorem Corridor.lift (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (hi : i ∉ X) (hiw : i ≠ w) : i ∈ lifted X E N B := by
  rw [a.moved]
  exact mem_erase.mpr ⟨hiw, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩

theorem Corridor.locate (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (u : Splice v C E X e w B R)
    (hi : i ∉ X) (hiw : i ≠ w) :
    ∃ j ∉ X, j ≠ e ∧ R j = N i := by
  obtain ⟨_, k, hk, he⟩ := mem_lifted.mp (a.lift hi hiw)
  obtain ⟨g, hg, hgb⟩ := a.bare k (mem_sdiff.mp hk).2
  obtain ⟨j, hj⟩ := u.cover g
  have hjE : j ∉ E := fun h => hg (u.inside _ h hj)
  have hjX : j ∉ X := by
    intro hm
    have hjk := a.unique j k g ((u.same _ hm) ▸ hj) (by rw [hgb]; exact mem_singleton_self _)
    exact (mem_sdiff.mp (mem_sdiff.mp hk).1).2 (hjk ▸ hm)
  obtain ⟨g', _, hgr⟩ := u.bare j hjE
  have hgg : g = g' := mem_singleton.mp (hgr ▸ hj)
  exact ⟨j, hjX, fun h => hjE (h.symm ▸ a.active_pair), by rw [he, hgb, hgr, hgg]⟩

omit [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G] in
theorem advance_le : advance v s N X w R ≤ edge v s N := fun _ _ h => zone_le _ _ h.1

theorem Corridor.rise (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (u : Splice v C E X e w B R)
    (n : Inventory C s P N) (generic : ∀ i, Function.Injective (value v i))
    (clear : Quartet.Clear (edge v s N))
    (hi : i ∉ X) (hiw : i ≠ w) (move : R i ≠ N i) :
    ∃ j ∉ X, j ≠ w ∧ R w = N j ∧ Walk (advance v s N X w R) j i := by
  let step (j k : I) := j ≠ w ∧ advance v s N X w R j k
  have le : step ≤ edge v s N := fun j k h => advance_le j k h.2
  obtain ⟨j, hmin, path⟩ := source_path (clear_sub clear le) i
  have hj : j ∉ X ∧ j ≠ w ∧ R j ≠ N j := by
    rcases path.cases_head with h | ⟨k, hk, _⟩
    · subst j; exact ⟨hi, hiw, move⟩
    obtain ⟨hjw, ⟨h₁, _, _, he⟩, hR⟩ := hk
    exact ⟨h₁, hjw, fun h => (ne_of_lt he.2.2) (congrArg (value v j) (h.symm.trans hR))⟩
  obtain ⟨k, hk, _, hkR⟩ := a.locate u hj.1 hj.2.1
  have hkw : k = w := by
    by_contra hn
    have hks : k ≠ s := fun h => hk (h.symm ▸ a.chamber.hole)
    have hjs : j ≠ s := fun h => hj.1 (h.symm ▸ a.chamber.hole)
    have hne : N k ≠ R k := by
      intro he
      obtain ⟨g, _, hg⟩ := n.bare j hjs (a.outer_bare n (a.lift hj.1 hj.2.1))
      have hgj : g ∈ N j := by rw [hg]; exact mem_singleton_self _
      have heq := n.unique k j g ((he.trans hkR).symm ▸ hgj) hgj
      exact hj.2.2 (heq ▸ hkR)
    have hlt := lt_of_le_of_ne ((a.gain.1 k hks).trans (u.more k hn)) ((generic k).ne hne)
    exact hmin k ⟨hn, ⟨hk, hj.1, hj.2.1, hks, hjs, hkR ▸ hlt⟩, hkR⟩
  subst k
  exact ⟨j, hj.1, hj.2.1, hkR,
    Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _ path⟩

theorem Corridor.end_moved (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (u : Splice v C E X e w B R) (n : Inventory C s P N) : R e ≠ N e := by
  have he : e ∉ X := fun h => a.out (a.chamber.sub h)
  obtain ⟨g, _, hge⟩ := n.bare e a.es (a.outer_bare n (a.lift he a.long.symm))
  intro heq
  have hc := congrArg Finset.card heq
  rw [u.pair, a.pair_size, hge, card_singleton] at hc
  omega

theorem Corridor.sole (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (u : Splice v C E X e w B R)
    (n : Inventory C s P N) (generic : ∀ i, Function.Injective (value v i))
    (clear : Quartet.Clear (edge v s N)) (hi : i ∉ X) (hiw : i ≠ w) :
    value v i (R w) ≤ value v i (N i) := by
  by_cases same : R i = N i
  · have hie : i ≠ e := fun h => a.end_moved u n (h ▸ same)
    rw [← same]
    exact u.max i hi hiw hie
  obtain ⟨j, hj, _, hR, hpath⟩ := a.rise u n generic clear hi hiw same
  rw [hR]
  apply le_of_not_gt
  intro hlt
  exact no_loop clear (Relation.ReflTransGen.mono advance_le _ _ hpath)
    ⟨fun h => hi (h.symm ▸ a.chamber.hole), fun h => hj (h.symm ▸ a.chamber.hole), hlt⟩

theorem Corridor.first_price (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (u : Splice v C E X e w B R)
    (n : Inventory C s P N) (generic : ∀ i, Function.Injective (value v i))
    (clear : Quartet.Clear (edge v s N))
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N)
    (hu : Covers v C U s U) (no : ¬∃ m : OwnerMap I G, IsEFX v m) :
    value v w (N w) < value v w (R w) ∧ Walk (advance v s N X w R) w e := by
  have he : e ∉ X := fun h => a.out (a.chamber.sub h)
  obtain ⟨j, hj, hjw, hR, hpath⟩ :=
    a.rise u n generic clear he a.long.symm (a.end_moved u n)
  obtain ⟨k, hk, hk'⟩ := a.chamber.pure_incoming a.toCross hv hf n hu no (a.lift hj hjw)
  have hkw : k = w := by
    by_contra hn
    exact hk'.2.2.not_ge (hR ▸ a.sole u n generic clear hk hn)
  subst k
  exact ⟨by rw [hR]; exact hk'.2.2, hpath.head ⟨⟨hk, hj, hjw, hk'⟩, hR⟩⟩

#print axioms Corridor.splice
#print axioms Corridor.sole
#print axioms Corridor.first_price
end EFXNPlusFive.FreeHole
