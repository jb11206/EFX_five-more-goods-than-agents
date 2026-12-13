import EFXNPlusFive.PaidSource
import EFXNPlusFive.Quartet

/-!
# A homogeneous pure cut: physical remount

The four charged positions are the rows not holding exterior singletons.
They may be four paid pairs, or three paid pairs and a reserved active atom.
The outside singleton split follows from the original eligibility graph;
neither this split nor a protected starting allocation is a hypothesis.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous
open Finset PaidFour
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P D : Finset I} {B : I → Finset G}
  {h : G} {ρ : I}

def Top (v : I → G → ℝ) (C : Finset G) (i : I) (h : G) :=
  h ∈ C ∧ ∀ g ∈ C, v i g ≤ v i h

structure Cut (v : I → G → ℝ) (C : Finset G) (D : Finset I) (h : G) : Prop where
  common : ∀ i ∈ D, Top v C i h
  defect : (D.biUnion (eligible v C)).card + 2 ≤ D.card

/-- A literal partial allocation. Exactly four rows use active labels.
We allow them to use one or two during the remount. -/
structure Charged (v : I → G → ℝ) (C : Finset G) (P : Finset I)
    (B : I → Finset G) : Prop where
  four : P.card = 4
  active : ∀ i ∈ P, ((B i).card = 1 ∨ (B i).card = 2) ∧ B i ⊆ C
  bare : ∀ i ∉ P, ∃ g, g ∉ C ∧ B i = {g}
  outside : ∀ g ∉ C, ∃ i, g ∈ B i
  unique : ∀ i j g, g ∈ B i → g ∈ B j → i = j
  paid : ∀ i g, g ∈ C → v i g ≤ value v i (B i)

structure Reserve (v : I → G → ℝ) (C : Finset G) (h : G)
    (ρ : I) (P : Finset I) (B : I → Finset G) : Prop extends Charged v C P B where
  owner : ρ ∈ P
  held : B ρ = {h}
  pairs : ∀ i ∈ P, i ≠ ρ → (B i).card = 2

/-- The two exterior pairs are held by rows at which h is not a top.
In particular the reserve itself is on D. -/
structure Protected (v : I → G → ℝ) (C : Finset G) (D : Finset I) (h : G)
    (ρ : I) (P : Finset I) (B : I → Finset G) : Prop extends Reserve v C h ρ P B where
  cut : Cut v C D h
  inside : ρ ∈ D
  din : (P ∩ D).card = 2
  dout : (P \ D).card = 2
  low : ∀ i ∈ P \ D, ¬Top v C i h
  dlabels : (D \ P).biUnion B = D.biUnion (eligible v C)
  olabels : (univ \ (D ∪ P)).biUnion B = (univ \ C) \ D.biUnion (eligible v C)
  ceiling : ∀ g ∈ (univ \ (D ∪ P)).biUnion B, ∀ i ∈ D, v i g < v i h

theorem charged (s : PaidFour v C P B) : Charged v C P B where
  four := s.four
  active i hi := ⟨Or.inr (s.pair i hi).1, (s.pair i hi).2⟩
  bare := s.bare
  outside := s.outside
  unique := s.unique
  paid := s.paid

theorem Charged.single (s : Charged v C P B) {i : I} (hi : i ∉ P)
    {x : G} (hx : x ∈ B i) : x ∈ eligible v C i := by
  obtain ⟨g,hg,he⟩ := s.bare i hi
  rw [he, mem_singleton] at hx
  subst x
  exact mem_eligible.mpr ⟨hg, fun t ht => by simpa [he,value] using s.paid i t ht⟩

theorem Charged.distinct (s : Charged v C P B) (X : Finset I) :
    (↑X : Set I).PairwiseDisjoint B := by
  intro i _ j _ ne
  exact disjoint_left.mpr fun {_} hx hy => ne (s.unique i j _ hx hy)

theorem Charged.inside_count (s : Charged v C P B) (D : Finset I) :
    ((D \ P).biUnion B).card + (P ∩ D).card = D.card := by
  have hb (i : I) (hi : i ∈ D \ P) : (B i).card = 1 := by
    obtain ⟨x,_,he⟩ := s.bare i (mem_sdiff.mp hi).2
    rw [he,card_singleton]
  rw [card_biUnion (s.distinct _), sum_eq_card_nsmul hb, inter_comm]
  simp

theorem Charged.inside_labels (s : Charged v C P B) (D : Finset I) :
    (D \ P).biUnion B ⊆ D.biUnion (eligible v C) := by
  intro x hx
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,s.single (mem_sdiff.mp hi).2 hi'⟩

theorem Charged.confinement (s : Charged v C P B) (d : Cut v C D h) :
    2 ≤ (P ∩ D).card ∧ (P \ D).card ≤ 2 := by
  have := s.inside_count D
  have := card_le_card (s.inside_labels D)
  have := d.defect
  have := card_sdiff_add_card_inter P D
  have := s.four
  omega

theorem Charged.split (s : Charged v C P B) (d : Cut v C D h)
    (sat : (P \ D).card = 2) :
    (P ∩ D).card = 2 ∧
    (D \ P).biUnion B = D.biUnion (eligible v C) ∧
    (univ \ (D ∪ P)).biUnion B = (univ \ C) \ D.biUnion (eligible v C) := by
  have hp : (P ∩ D).card = 2 := by
    have := card_sdiff_add_card_inter P D
    have := s.four
    omega
  have hd : (D \ P).biUnion B = D.biUnion (eligible v C) := by
    apply eq_of_subset_of_card_le (s.inside_labels D)
    have := s.inside_count D
    have := d.defect
    omega
  refine ⟨hp,hd,?_⟩
  rw [← hd]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hx
    have ine := (mem_sdiff.mp hi).2
    have inp : i ∉ P := fun h => ine (mem_union_right _ h)
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_eligible.mp (s.single inp hi')).1⟩,?_⟩
    intro hx'
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hx'
    have e := s.unique i j x hi' hj'
    subst j
    exact ine (mem_union_left _ (mem_sdiff.mp hj).1)
  · intro hx
    obtain ⟨hn,hn'⟩ := mem_sdiff.mp hx
    have nx := (mem_sdiff.mp hn).2
    obtain ⟨i,hi⟩ := s.outside x nx
    have np : i ∉ P := fun ip => nx ((s.active _ ip).2 hi)
    refine mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,?_⟩,hi⟩
    intro hmem
    exact hn' (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨(mem_union.mp hmem).resolve_right np,np⟩,hi⟩)

theorem Reserve.top (s : Reserve v C h ρ P B) : Top v C ρ h := by
  have hs := (s.active _ s.owner).2
  rw [s.held] at hs
  exact ⟨hs (mem_singleton_self _),fun g hg => by simpa [s.held,value] using s.paid ρ g hg⟩

def lowRows (v : I → G → ℝ) (C : Finset G) (P : Finset I) (h : G) : Finset I := by
  classical
  exact P.filter fun i => ¬Top v C i h

@[simp] theorem mem_lowRows (i : I) :
    i ∈ lowRows v C P h ↔ i ∈ P ∧ ¬Top v C i h := by
  classical
  simp [lowRows]

theorem Reserve.low_or_protected (s : Reserve v C h ρ P B) (d : Cut v C D h) :
    (lowRows v C P h).card ≤ 1 ∨ Protected v C D h ρ P B := by
  by_cases hc : (lowRows v C P h).card ≤ 1
  · exact Or.inl hc
  have sub : lowRows v C P h ⊆ P \ D := by
    intro i hi
    obtain ⟨ip,il⟩ := (mem_lowRows i).mp hi
    exact mem_sdiff.mpr ⟨ip,fun id => il (d.common _ id)⟩
  have sat : (P \ D).card = 2 := by
    have := card_le_card sub
    have := (s.confinement d).2
    omega
  have eq := eq_of_subset_of_card_le sub (by omega)
  have lo (i : I) (hi : i ∈ P \ D) : ¬Top v C i h := by
    rw [← eq] at hi
    exact ((mem_lowRows i).mp hi).2
  obtain ⟨hp,hd,ho⟩ := s.split d sat
  right
  refine ⟨s,d,by_contra fun hn => lo ρ (mem_sdiff.mpr ⟨s.owner,hn⟩) s.top,
    hp,sat,lo,hd,ho,?_⟩
  intro g hg i hi
  rw [ho] at hg
  obtain ⟨hn,hn'⟩ := mem_sdiff.mp hg
  apply lt_of_not_ge
  intro he
  exact hn' (mem_biUnion.mpr ⟨i,hi,mem_eligible.mpr ⟨(mem_sdiff.mp hn).2,
    fun t ht => ((d.common i hi).2 t ht).trans he⟩⟩)

end
#print axioms Charged.confinement
#print axioms Charged.split
#print axioms Reserve.low_or_protected
end EFXNPlusFive.Homogeneous

