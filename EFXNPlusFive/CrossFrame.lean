import EFXNPlusFive.CrossPaths

/-!
# The unique entry into the released side

Exactly one old row of the released side is not accounted for by a
released pure label. The strict old graph from this row reaches every
other exterior row using only exterior pure labels after the entry.
The actual path to the new pair passes through this row; the disjoint
path to the persistent triple never enters the exterior.
-/

namespace EFXNPlusFive.FreeHole
open Finset Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U : Finset G} {P E Z : Finset I}
  {s t r e p q i j : I} {N W B : I → Finset G} {f : I → G}

def zoneEdge (v : I → G → ℝ) (s : I) (N : I → Finset G) (Z : Finset I)
    (t i j : I) : Prop := i ∉ Z ∧ j ∉ Z ∧ j ≠ t ∧ edge v s N i j

theorem zone_le : zoneEdge v s N Z t ≤ edge v s N := fun _ _ h => h.2.2.2

variable [DecidableEq G] [DecidableEq I] [Fintype I]

structure Frame (v : I → G → ℝ) (C : Finset G) (s : I) (P : Finset I)
    (N : I → Finset G) (U : Finset G) (r : I) (E : Finset I) (B : I → Finset G)
    (Z : Finset I) (e p q t : I) : Prop extends Cross v C s N U r E B Z e where
  roots : P = {p,q}
  different : p ≠ q
  left : Walk (link s P N B) p r
  prefixPath : Walk (link s P N B) q t
  suffixPath : Walk (link s P N B) t e
  outside : t ∉ Z
  lifted_eq : lifted Z E N B = (univ \ Z).erase t
  cone : ∀ i ∉ Z, Walk (zoneEdge v s N Z t) t i
  avoids : ∀ i, Walk (link s P N B) p i → i ∈ Z

theorem Cross.entry (a : Cross v C s N U r E B Z e) (hv : ∀ i g, 0 ≤ v i g)
    (hf : Floor v C s N) (n : Inventory C s P N) :
    ∃ t ∉ Z, lifted Z E N B = (univ \ Z).erase t := by
  let K := univ \ Z
  let L := lifted Z E N B
  have hsep : K ∩ E = {e} := by
    ext i
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hi, he⟩
      have hn := (mem_sdiff.mp hi).2
      exact a.third he (fun h => hn (h.symm ▸ a.side.hole))
        (fun h => hn (h.symm ▸ mem_of_mem_erase a.fixed))
    · rintro rfl
      exact ⟨mem_sdiff.mpr ⟨mem_univ _, a.out⟩, a.active_pair⟩
  have hc := card_sdiff_add_card_inter K E
  rw [hsep, card_singleton] at hc
  have hL : L.card = (K \ E).card := a.lifted_card hv hf n
  have hsub : L ⊆ K := lifted_sub
  obtain ⟨t, ht, htL⟩ := exists_mem_notMem_of_card_lt_card (show L.card < K.card by omega)
  exact ⟨t, (mem_sdiff.mp ht).2, eq_of_subset_of_card_le
    (subset_erase.mpr ⟨hsub, htL⟩) (by change (K.erase t).card ≤ L.card; rw [card_erase_of_mem ht]; omega)⟩

theorem Cross.enter (a : Cross v C s N U r E B Z e)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) (n : Inventory C s P N)
    (generic : ∀ i, Function.Injective (value v i))
    (hl : lifted Z E N B = (univ \ Z).erase t)
    (hp : p ∈ P) (path : Walk (link s P N B) p i) (hi : i ∉ Z) :
    Walk (link s P N B) p t ∧ Walk (link s P N B) t i := by
  have mem (j : I) (hj : j ∉ Z) (hjt : j ≠ t) : j ∈ lifted Z E N B := by
    rw [hl]; exact mem_erase.mpr ⟨hjt, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩
  induction path with
  | refl =>
    have hpt : p = t := by_contra fun h => a.lifted_bare n (mem p hi h) hp
    subst p; exact ⟨.refl, .refl⟩
  | @tail j i prev last ih =>
    by_cases he : i = t
    · subst i; exact ⟨prev.tail last, .refl⟩
    have hj := a.source_free hv hf (mem _ hi he) (a.link_edge n generic _ _ last)
    exact ⟨(ih hj).1, (ih hj).2.tail last⟩

theorem Frame.initial (a : Frame v C s P N U r E B Z e p q t) : p ∈ P := by
  rw [a.roots]; exact mem_insert_self _ _

theorem Frame.other (a : Frame v C s P N U r E B Z e p q t) : q ∈ P := by
  rw [a.roots]; exact mem_insert_of_mem (mem_singleton_self _)

theorem Frame.interior (a : Frame v C s P N U r E B Z e p q t) : p ∈ Z := a.avoids p .refl

theorem Frame.pure (a : Frame v C s P N U r E B Z e p q t)
    (hi : i ∉ Z) (hne : i ≠ t) : i ∈ lifted Z E N B := by
  rw [a.lifted_eq]
  exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩

theorem Frame.dominates (a : Frame v C s P N U r E B Z e p q t)
    (n : Inventory C s P N) (generic : ∀ i, Function.Injective (value v i))
    (hi : i ∉ Z) : Walk (edge v s N) q i :=
  (Relation.ReflTransGen.mono (a.link_edge n generic) _ _ a.prefixPath).trans
    (Relation.ReflTransGen.mono zone_le _ _ (a.cone i hi))

variable [Fintype G]

theorem Cross.ancestry (a : Cross v C s N U r E B Z e)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) (n : Inventory C s P N)
    (clear : Quartet.Clear (edge v s N)) (hu : Covers v C U s U)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (hl : lifted Z E N B = (univ \ Z).erase t) (hi : i ∉ Z) :
    Walk (zoneEdge v s N Z t) t i := by
  obtain ⟨x, hx, path⟩ := source_path (clear_sub clear (zone_le (Z := Z) (t := t))) i
  have hxn : x ∉ Z := by
    rcases path.cases_head with he | ⟨_, h, _⟩
    · exact he ▸ hi
    · exact h.1
  have hxt : x = t := by
    by_contra hn
    have hm : x ∈ lifted Z E N B := by
      rw [hl]; exact mem_erase.mpr ⟨hn, mem_sdiff.mpr ⟨mem_univ _, hxn⟩⟩
    obtain ⟨j, hj, h⟩ := a.pure_incoming hv hf n hu no hm
    exact hx j ⟨hj, hxn, hn, h⟩
  rwa [hxt] at path

theorem Cross.frame (a : Cross v C s N U r E B Z e)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) (n : Inventory C s P N)
    (generic : ∀ i, Function.Injective (value v i))
    (clear : Quartet.Clear (edge v s N)) (hu : Covers v C U s U)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) :
    ∃ p q t, Frame v C s P N U r E B Z e p q t := by
  obtain ⟨p, q, hpq, hP, pr, qe, hpe, _⟩ := a.paths n generic clear
  obtain ⟨t, ht, hl⟩ := a.entry hv hf n
  have hq : q ∈ P := by rw [hP]; simp
  have hp : p ∈ P := by rw [hP]; simp
  obtain ⟨qt, te⟩ := a.enter hv hf n generic hl hq qe a.out
  refine ⟨p, q, t, a, hP, hpq, pr, qt, te, ht, hl,
    fun _ hi => a.ancestry hv hf n clear hu no hl hi, ?_⟩
  intro i path
  by_contra hn
  exact hpe ((a.enter hv hf n generic hl hp path hn).1.trans te)

theorem Start.frame (n : Start v C f W s P N) (w : PaidThree v C E W)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i))
    (h8 : C.card = 8) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∃ U r E' B Z e p q t, Frame v C s P N U r E' B Z e p q t := by
  obtain ⟨U, r, E', B, Z, e, a⟩ := n.cross w hv generic h8 no no4
  obtain ⟨p, q, t, b⟩ :=
    a.frame hv n.floor n.choice.toInventory generic n.clear
      (a.whole hv generic n.rank.mark n.rank.top a.side.hole) no
  exact ⟨_, _, _, _, _, _, _, _, _, b⟩

#print axioms Cross.frame
#print axioms Start.frame
end EFXNPlusFive.FreeHole
