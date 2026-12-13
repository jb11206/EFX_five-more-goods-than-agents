import EFXNPlusFive.CrossCore

/-!
# Rebase the physical pure stock on the smaller H-chamber

The minimal chamber need not equal the terminal failed set. Pull
its exterior pure labels back to the old assignment. Exactly one
exterior row w is missing. The previously proved nontrivial suffix
ensures that w is not the current pair holder.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J L : Finset G} {P E Z X Y : Finset I}
  {s t r e p q i j α w : I} {N W B : I → Finset G} {f : I → G} {d x y b l m : G}
  [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]

theorem Chamber.reject (c : Chamber v C U s r p Z E X B)
    (a : Cross v C s N U r E B Z e) (hv : ∀ i g, 0 ≤ v i g)
    (hi : i ∈ X) {D : Finset G} (h : Covers v C U i D) (hj : j ∉ X.erase s) :
    value v i (B j) < value v i D := by
  by_cases he : j ∈ E
  · apply a.reject hv (c.sub hi) h
    intro hmem
    obtain ⟨hjs, hjz⟩ := mem_erase.mp hmem
    have hjr : j = r := by_contra (fun hn => a.out ((a.third he hjs hn) ▸ hjz))
    exact hj (mem_erase.mpr ⟨hjs, hjr.symm ▸ c.triple⟩)
  obtain ⟨g, hg, hbg⟩ := a.bare j he
  by_contra hn
  have hle := le_of_not_gt hn
  have hc : Covers v C U i (B j) :=
    ⟨fun _ hx => (h.1 _ hx).trans hle, fun _ hx => (h.2 _ hx).trans hle⟩
  have hm : g ∈ X.biUnion (headS v C U) :=
    mem_biUnion.mpr ⟨i, hi, mem_headS.mpr ⟨hg, hbg ▸ hc⟩⟩
  rw [← c.labels] at hm
  obtain ⟨k, hk, hgk⟩ := mem_biUnion.mp hm
  have heq := a.unique j k g (by rw [hbg]; exact mem_singleton_self _) hgk
  exact hj (mem_erase.mpr ⟨fun h => he (h.symm ▸ a.first.1), heq.symm ▸ (mem_sdiff.mp hk).1⟩)

omit [Fintype G] in
theorem Cross.outer_bare (a : Cross v C s N U r E B Z e) (n : Inventory C s P N)
    (hi : i ∈ lifted X E N B) : i ∉ P := by
  obtain ⟨_, j, hj, he⟩ := mem_lifted.mp hi
  obtain ⟨x, hx, h⟩ := a.bare _ (mem_sdiff.mp hj).2
  exact fun hip => hx ((n.pair _ hip).2 (by rw [he, h]; exact mem_singleton_self _))

theorem Chamber.reject_old (c : Chamber v C U s r p Z E X B)
    (a : Cross v C s N U r E B Z e) (hv : ∀ i g, 0 ≤ v i g)
    (hi : i ∈ X) {D : Finset G} (h : Covers v C U i D) (hj : j ∈ lifted X E N B) :
    value v i (N j) < value v i D := by
  obtain ⟨_, k, hk, he⟩ := mem_lifted.mp hj
  have hkn := (mem_sdiff.mp (mem_sdiff.mp hk).1).2
  rw [he]
  exact c.reject a hv hi h (fun h => hkn (mem_of_mem_erase h))

theorem Chamber.incoming (c : Chamber v C U s r p Z E X B)
    (a : Cross v C s N U r E B Z e) (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N)
    (hi : i ∈ lifted X E N B) (hj : edge v s N j i) : j ∉ X := by
  intro hjx
  exact hj.2.2.not_ge (c.reject_old a hv hjx (a.before hf j hj.1) hi).le

theorem Chamber.lifted_card (c : Chamber v C U s r p Z E X B)
    (a : Cross v C s N U r E B Z e)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) (n : Inventory C s P N) :
    (lifted X E N B).card = ((univ \ X) \ E).card := by
  let K := (univ \ X) \ E
  let L := lifted X E N B
  have heq : L.biUnion N = K.biUnion B := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨_, j, hj, he⟩ := mem_lifted.mp hi
      exact mem_biUnion.mpr ⟨j, hj, he ▸ hxi⟩
    · intro hx
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
      obtain ⟨g, hg, hgj⟩ := a.bare j (mem_sdiff.mp hj).2
      rw [hgj, mem_singleton] at hxj
      subst x
      obtain ⟨i, hi⟩ := n.cover g
      have his : i ≠ s := fun h => hg (n.quartet.2 (h ▸ hi))
      have hip : i ∉ P := fun h => hg ((n.pair _ h).2 hi)
      obtain ⟨y, _, hy⟩ := n.bare i his hip
      have hgy : g = y := mem_singleton.mp (hy ▸ hi)
      have he : N i = B j := by rw [hy, hgj, hgy]
      have hiz : i ∉ X := by
        intro hz
        have hjz := (mem_sdiff.mp (mem_sdiff.mp hj).1).2
        have hlt := c.reject a hv hz (a.before hf i his) (j := j)
          (fun h => hjz (mem_of_mem_erase h))
        rw [he] at hlt
        exact lt_irrefl _ hlt
      exact mem_biUnion.mpr ⟨i, mem_lifted.mpr ⟨hiz, j, hj, he⟩, hi⟩
  have hl (i : I) (hi : i ∈ L) : (N i).card = 1 := by
    obtain ⟨_, j, hj, he⟩ := mem_lifted.mp hi
    obtain ⟨_, _, hj'⟩ := a.bare j (mem_sdiff.mp hj).2
    rw [he, hj', card_singleton]
  have hk (j : I) (hj : j ∈ K) : (B j).card = 1 := by
    obtain ⟨_, _, hj'⟩ := a.bare j (mem_sdiff.mp hj).2
    rw [hj', card_singleton]
  have hc := congrArg Finset.card heq
  rw [card_biUnion (n.active.disjoint _), card_biUnion (a.disjoint _),
    sum_eq_card_nsmul hl, sum_eq_card_nsmul hk] at hc
  simpa using hc


theorem Chamber.entry (c : Chamber v C U s r p Z E X B)
    (a : Cross v C s N U r E B Z e) (hv : ∀ i g, 0 ≤ v i g)
    (hf : Floor v C s N) (n : Inventory C s P N) :
    ∃ t ∉ X, lifted X E N B = (univ \ X).erase t := by
  let K := univ \ X
  let L := lifted X E N B
  have hsep : K ∩ E = {e} := by
    ext i
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hi, he⟩
      have hn := (mem_sdiff.mp hi).2
      exact a.third he (fun h => hn (h.symm ▸ c.hole))
        (fun h => hn (h.symm ▸ c.triple))
    · rintro rfl
      exact ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => a.out (c.sub h)⟩, a.active_pair⟩
  have hc := card_sdiff_add_card_inter K E
  rw [hsep, card_singleton] at hc
  have hL : L.card = (K \ E).card := c.lifted_card a hv hf n
  have hsub : L ⊆ K := lifted_sub
  obtain ⟨t, ht, htL⟩ := exists_mem_notMem_of_card_lt_card (show L.card < K.card by omega)
  exact ⟨t, (mem_sdiff.mp ht).2, eq_of_subset_of_card_le
    (subset_erase.mpr ⟨hsub, htL⟩) (by change (K.erase t).card ≤ L.card; rw [card_erase_of_mem ht]; omega)⟩


theorem Charged.further (a : Charged v C s P N U r E B Z e p q t d x y b l m α)
    (c : Chamber v C U s r p Z E X B)
    (hl : lifted X E N B = (univ \ X).erase w) : w ≠ e := by
  obtain ⟨he, k, hk, hnk⟩ := mem_lifted.mp (a.pure a.out (Ne.symm a.nontrivial))
  obtain ⟨hkK, hkE⟩ := mem_sdiff.mp hk
  have hke : k ∉ X := fun h => (mem_sdiff.mp hkK).2 (c.sub h)
  have hm : e ∈ lifted X E N B := mem_lifted.mpr
    ⟨fun h => he (c.sub h), k, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hke⟩, hkE⟩, hnk⟩
  rw [hl] at hm
  exact (mem_erase.mp hm).1.symm

theorem Chamber.pure_incoming (c : Chamber v C U s r p Z E X B)
    (a : Cross v C s N U r E B Z e)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) (n : Inventory C s P N)
    (hu : Covers v C U s U)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (hi : t ∈ lifted X E N B) :
    ∃ j ∉ X, edge v s N j t := by
  by_contra hn
  obtain ⟨htz, j, hj, he⟩ := mem_lifted.mp hi
  have hts : t ≠ s := fun h => htz (h.symm ▸ c.hole)
  obtain ⟨d, hdc, hdu, hd⟩ := a.spare n
  obtain ⟨m, hfree, hc⟩ := a.placement hv hf n hu hd hdu
  have htp : t ∉ insert s P := fun h => (mem_insert.mp h).elim hts (a.outer_bare n hi)
  apply no
  apply m.bare_exit_of_one_spare hv hdc hfree hc htp
  intro i
  rw [offer_off _ hts]
  by_cases his : i = s
  · subst i
    rw [offer_here, he]
    have hjn := (mem_sdiff.mp (mem_sdiff.mp hj).1).2
    exact (c.reject a hv c.hole hu (fun h => hjn (mem_of_mem_erase h))).le
  rw [offer_off _ his]
  apply le_of_not_gt
  intro hlt
  have h : edge v s N i t := ⟨his, hts, hlt⟩
  exact hn ⟨i, c.incoming a hv hf hi h, h⟩



/-- Every arrow in the actual shift has its tail and head in the exterior,
is a strict old arrow, avoids the entry as head, and preserves the real good. -/
def advance (v : I → G → ℝ) (s : I) (N : I → Finset G) (X : Finset I)
    (w : I) (B : I → Finset G) (i j : I) : Prop :=
  zoneEdge v s N X w i j ∧ B i = N j

theorem Chamber.enter (c : Chamber v C U s r p Z E X B)
    (a : Cross v C s N U r E B Z e)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) (n : Inventory C s P N)
    (generic : ∀ i, Function.Injective (value v i))
    (hl : lifted X E N B = (univ \ X).erase w)
    (hq : q ∈ P) (path : Walk (link s P N B) q i) (hi : i ∉ X) :
    Walk (link s P N B) q w ∧ Walk (advance v s N X w B) w i := by
  have mem (j : I) (hj : j ∉ X) (hjw : j ≠ w) : j ∈ lifted X E N B := by
    rw [hl]; exact mem_erase.mpr ⟨hjw, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩
  induction path with
  | refl =>
    have hqw : q = w := by_contra fun h => a.outer_bare n (mem q hi h) hq
    subst q; exact ⟨.refl, .refl⟩
  | @tail j i prev last ih =>
    by_cases he : i = w
    · subst i; exact ⟨prev.tail last, .refl⟩
    have ha := a.link_edge n generic _ _ last
    have hj := c.incoming a hv hf (mem _ hi he) ha
    exact ⟨(ih hj).1, (ih hj).2.tail ⟨⟨hj, hi, he, ha⟩, last.2.2.2.2⟩⟩

theorem Chamber.ancestry (c : Chamber v C U s r p Z E X B)
    (a : Cross v C s N U r E B Z e)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) (n : Inventory C s P N)
    (clear : Quartet.Clear (edge v s N)) (hu : Covers v C U s U)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (hl : lifted X E N B = (univ \ X).erase t) (hi : i ∉ X) :
    Walk (zoneEdge v s N X t) t i := by
  obtain ⟨x, hx, path⟩ := source_path (clear_sub clear (zone_le (Z := X) (t := t))) i
  have hxn : x ∉ X := by
    rcases path.cases_head with he | ⟨_, h, _⟩
    · exact he ▸ hi
    · exact h.1
  have hxt : x = t := by
    by_contra hn
    have hm : x ∈ lifted X E N B := by
      rw [hl]; exact mem_erase.mpr ⟨hn, mem_sdiff.mpr ⟨mem_univ _, hxn⟩⟩
    obtain ⟨j, hj, h⟩ := c.pure_incoming a hv hf n hu no hm
    exact hx j ⟨hj, hxn, hn, h⟩
  rwa [hxt] at path


/-- All information needed for the exterior price tests, now without
any dependence on the original choice of top labels or rank assumption. -/
structure Corridor (v : I → G → ℝ) (C : Finset G) (s : I) (P : Finset I)
    (N : I → Finset G) (U : Finset G) (r : I) (E : Finset I) (B : I → Finset G)
    (Z : Finset I) (e p q t : I) (d x y b l m : G) (α : I)
    (X : Finset I) (w : I) :
    Prop extends Charged v C s P N U r E B Z e p q t d x y b l m α where
  chamber : Chamber v C U s r p Z E X B
  root : w ∉ X
  long : w ≠ e
  moved : lifted X E N B = (univ \ X).erase w
  pred : Walk (link s P N B) q w
  shift : Walk (advance v s N X w B) w e
  reach : ∀ i ∉ X, Walk (zoneEdge v s N X w) w i
  follow : ∀ i ∉ X, Walk (edge v s N) q i
  arm : α ∈ X

theorem Charged.corridor (a : Charged v C s P N U r E B Z e p q t d x y b l m α)
    (n : Inventory C s P N) (hf : Floor v C s N) (hv : ∀ i g, 0 ≤ v i g)
    (generic : ∀ i, Function.Injective (value v i))
    (clear : Quartet.Clear (edge v s N)) (hu : Covers v C U s U)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) :
    ∃ X w, Corridor v C s P N U r E B Z e p q t d x y b l m α X w := by
  obtain ⟨X, c⟩ := a.chamber n hf hv
  obtain ⟨w, hw, hl⟩ := c.entry a.toCross hv hf n
  obtain ⟨qw, we⟩ := c.enter a.toCross hv hf n generic hl a.other
    (a.prefixPath.trans a.suffixPath) (fun h => a.out (c.sub h))
  have cone (i : I) (hi : i ∉ X) := c.ancestry a.toCross hv hf n clear hu no hl hi
  have follow (i : I) (hi : i ∉ X) : Walk (edge v s N) q i :=
    (Relation.ReflTransGen.mono (a.link_edge n generic) _ _ qw).trans
      (Relation.ReflTransGen.mono zone_le _ _ (cone i hi))
  exact ⟨X, w, a, c, hw, a.further c hl, hl, qw, we, cone, follow,
    by_contra fun h => a.separate (follow α h)⟩

#print axioms Charged.corridor
end EFXNPlusFive.FreeHole
