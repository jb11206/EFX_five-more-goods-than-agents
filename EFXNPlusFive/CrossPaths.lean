import EFXNPlusFive.TerminalCross

/-!
# Superpose the selected and terminal assignments

Link one row to another precisely when the former now holds the
latter's old pure singleton. These links are strict pre-creation arrows.
They have unique successors, so the two changed active receipts must
be supplied by paths starting at the two different original pair seats.
-/

namespace EFXNPlusFive.FreeHole
open Finset Quartet

variable {I G : Type*} {v : I → G → ℝ} {C U : Finset G} {P E Z : Finset I}
  {s t r e p q i j : I} {N W B : I → Finset G} {f : I → G}

/-- A path with a unique successor cannot end at two distinct sinks. -/
theorem sink_unique {R : I → I → Prop}
    (funct : ∀ i j k, R i j → R i k → j = k)
    (hi : ∀ j, ¬ R i j) (hj : ∀ k, ¬ R j k)
    (p₁ : Walk R t i) (p₂ : Walk R t j) : i = j := by
  induction p₁ using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases p₂.cases_head with h | ⟨k, hk, _⟩
    · exact h
    · exact (hi k hk).elim
  | @head a c h _ ih =>
    rcases p₂.cases_head with h' | ⟨k, hk, hkj⟩
    · subst a; exact (hj _ h).elim
    · exact ih ((funct _ _ _ hk h) ▸ hkj)

def link (s : I) (P : Finset I) (N B : I → Finset G) (i j : I) : Prop :=
  i ≠ s ∧ j ≠ s ∧ j ∉ P ∧ i ≠ j ∧ B i = N j

theorem Inventory.link_function (n : Inventory C s P N)
    (i j k : I) (h₁ : link s P N B i j) (h₂ : link s P N B i k) : j = k := by
  obtain ⟨_, hj, hjp, _, hbj⟩ := h₁
  obtain ⟨_, _, _, _, hbk⟩ := h₂
  obtain ⟨g, _, hg⟩ := n.bare j hj hjp
  have hm : g ∈ N j := by rw [hg]; exact mem_singleton_self _
  exact n.unique _ _ _ hm ((hbj.symm.trans hbk) ▸ hm)

theorem Inventory.link_changed (n : Inventory C s P N)
    (h : link s P N B i j) : N i ≠ B i := by
  obtain ⟨_, hj, hjp, hij, he⟩ := h
  obtain ⟨g, _, hg⟩ := n.bare j hj hjp
  have hm : g ∈ N j := by rw [hg]; exact mem_singleton_self _
  exact fun hi => hij (n.unique _ _ _ ((hi.trans he).symm ▸ hm) hm)

theorem clear_sub {Q R : I → I → Prop} (h : Quartet.Clear R) (hsub : Q ≤ R) :
    Quartet.Clear Q := by
  intro S hs
  obtain ⟨i, hi, hno⟩ := h _ hs
  exact ⟨i, hi, fun j hj hh => hno j hj (hsub j i hh)⟩

variable [DecidableEq G] [DecidableEq I] [Fintype I]

theorem Cross.link_edge (a : Cross v C s N U r E B Z e)
    (n : Inventory C s P N) (generic : ∀ i, Function.Injective (value v i)) :
    link s P N B ≤ edge v s N := by
  intro i j h
  have hn := n.link_changed h
  obtain ⟨hi, hj, _, _, he⟩ := h
  exact ⟨hi, hj, he ▸ lt_of_le_of_ne (a.gain.1 i hi) ((generic i).ne hn)⟩

theorem Cross.sink (a : Cross v C s N U r E B Z e) (n : Inventory C s P N)
    (hi : i ∈ E) (j : I) : ¬ link s P N B i j := by
  rintro ⟨_, hj, hjp, _, he⟩
  obtain ⟨g, hg, hgj⟩ := n.bare j hj hjp
  exact hg (a.inside _ hi (by rw [he, hgj]; exact mem_singleton_self _))

theorem Cross.root_path (a : Cross v C s N U r E B Z e) (n : Inventory C s P N)
    (generic : ∀ i, Function.Injective (value v i)) (clear : Quartet.Clear (edge v s N))
    (hi : i ∈ E) (his : i ≠ s) : ∃ p ∈ P, Walk (link s P N B) p i := by
  obtain ⟨p, hs, path⟩ := source_path (clear_sub clear (a.link_edge n generic)) i
  refine ⟨p, ?_, path⟩
  have hps : p ≠ s := by
    rcases path.cases_head with h | ⟨_, h, _⟩
    · exact h ▸ his
    · exact h.1
  by_contra hnp
  obtain ⟨g, hg, hgp⟩ := n.bare p hps hnp
  obtain ⟨j, hj⟩ := a.cover g
  have hjE : j ∉ E := fun h => hg (a.inside _ h hj)
  have hjs : j ≠ s := fun h => hjE (h.symm ▸ a.first.1)
  obtain ⟨y, _, hy⟩ := a.bare j hjE
  have hgy : g = y := mem_singleton.mp (hy ▸ hj)
  have hbj : B j = N p := by rw [hy, hgp, hgy]
  have hjp : j = p := by_contra (fun h => hs j ⟨hjs, hps, hnp, h, hbj⟩)
  subst j
  rcases path.cases_head with h | ⟨k, hk, _⟩
  · exact hjE (h.symm ▸ hi)
  · exact n.link_changed hk hbj.symm

theorem Cross.paths (a : Cross v C s N U r E B Z e) (n : Inventory C s P N)
    (generic : ∀ i, Function.Injective (value v i)) (clear : Quartet.Clear (edge v s N)) :
    ∃ p q, p ≠ q ∧ P = {p,q} ∧
      Walk (link s P N B) p r ∧ Walk (link s P N B) q e ∧
      ¬ Walk (link s P N B) p e ∧ ¬ Walk (link s P N B) q r := by
  obtain ⟨p, hp, hpr⟩ := a.root_path n generic clear a.second.1 (Ne.symm a.distinct)
  obtain ⟨q, hq, hqe⟩ := a.root_path n generic clear a.active_pair a.es
  have hsep (i : I) (h₁ : Walk (link s P N B) i r) (h₂ : Walk (link s P N B) i e) : False :=
    a.er (sink_unique n.link_function (a.sink n a.active_pair) (a.sink n a.second.1) h₂ h₁)
  have hpq : p ≠ q := fun h => hsep p hpr (h.symm ▸ hqe)
  have heq : P = {p,q} := (eq_of_subset_of_card_le
    (insert_subset hp (singleton_subset_iff.mpr hq)) (by rw [card_pair hpq, n.two])).symm
  exact ⟨p, q, hpq, heq, hpr, hqe, hsep _ hpr, fun h => hsep _ h hqe⟩

#print axioms Cross.paths
end EFXNPlusFive.FreeHole
