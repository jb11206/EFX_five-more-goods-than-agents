import EFXNPlusFive.CrossParallel
import EFXNPlusFive.CrossPadding

/-!
# Compatibility at the common inner bill

J is the largest C atom or exterior singleton price, not the price
of one selected singleton. All H(U)-paid inner seats therefore pay J.
Compatibility is computed at J, keeping the same actual inner goods.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C S T U V D : Finset G}
    {X : Finset I} {i j h : I} {g k : G} [DecidableEq G]

def Clears (v : I → G → ℝ) (C S : Finset G) (i : I) (D : Finset G) : Prop :=
  (∀ g ∈ C, v i g ≤ value v i D) ∧ ∀ g ∈ S, v i g ≤ value v i D

noncomputable def jGraph (v : I → G → ℝ) (C S T : Finset G) (i : I) : Finset G := by
  classical
  exact T.filter fun g => Clears v C S i {g}

omit [DecidableEq G] in
@[simp] theorem mem_jGraph :
    g ∈ jGraph v C S T i ↔ g ∈ T ∧ Clears v C S i {g} := by
  classical
  simp [jGraph]

omit [DecidableEq G] in
theorem Clears.at (a : Clears v C S i D) (hk : k ∈ S) : AtFloor v C k i D :=
  ⟨a.1, a.2 _ hk⟩

omit [DecidableEq G] in
theorem Clears.up (a : Clears v C S i D) (h : value v i D ≤ value v i V) :
    Clears v C S i V :=
  ⟨fun _ hg => (a.1 _ hg).trans h, fun _ hg => (a.2 _ hg).trans h⟩

variable [Fintype G]

theorem clears_of_heads (hi : i ∈ X) (h : Covers v C U i D) :
    Clears v C (outerS v C U X) i D :=
  ⟨h.1, fun _ hz => (outerS_lt hz hi h).le⟩

/-- The physical neighbourhood with H and J gates. -/
structure Network (v : I → G → ℝ) (C U S T : Finset G) (X : Finset I) : Prop where
  split : Partition C S T
  high : TwoCore (headS v C U) X
  top : X.biUnion (headS v C U) = T
  low : TwoCore (jGraph v C S T) X
  bottom : X.biUnion (jGraph v C S T) = T
  enlarge : ∀ i ∈ X, headS v C U i ⊆ jGraph v C S T i
  charge : ∀ i ∈ X, ∀ D, Covers v C U i D → Clears v C S i D
  attain : ∀ i ∈ X, ∃ g ∈ U, Covers v C U i (U.erase g)

theorem network (h : TwoCore (headS v C U) X)
    (peak : ∀ i ∈ X, ∃ g ∈ U, Covers v C U i (U.erase g)) :
    Network v C U (outerS v C U X) (X.biUnion (headS v C U)) X := by
  let R := jGraph v C (outerS v C U X) (X.biUnion (headS v C U))
  have le : ∀ i ∈ X, headS v C U i ⊆ R i := by
    intro i hi g hg
    exact mem_jGraph.mpr ⟨mem_biUnion.mpr ⟨i, hi, hg⟩, clears_of_heads hi (mem_headS.mp hg).2⟩
  have full : X.biUnion R = X.biUnion (headS v C U) := by
    ext g
    constructor
    · intro hg
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hg
      exact (mem_jGraph.mp hi).1
    · intro hg
      obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hg
      exact mem_biUnion.mpr ⟨i, hi, le _ hi hm⟩
  exact ⟨split_partition _ _ _ _, h, rfl, h.enlarge le full.subset, full, le,
    fun _ hi _ hd => clears_of_heads hi hd, peak⟩

variable [DecidableEq I]

theorem Network.joint (a : Network v C U S T X)
    (hi : i ∈ X) (hj : j ∈ X) (hne : ¬ Parallel (jGraph v C S T) X i j) :
    j ∈ X.erase i ∧ Seats (jGraph v C S T) ((X.erase i).erase j) T := by
  obtain ⟨ne, hs⟩ := a.low.reserve hi hj hne
  exact ⟨mem_erase.mpr ⟨ne.symm, hj⟩, by rwa [a.bottom] at hs⟩

theorem Network.either (a : Network v C U S T X)
    (hi : i ∈ X) : ∃ j ∈ X.erase i, Seats (headS v C U) ((X.erase i).erase j) T := by
  obtain ⟨j, hj, hs⟩ := a.high.expose hi
  exact ⟨j, hj, by rwa [a.top] at hs⟩

theorem Network.expose_j (a : Network v C U S T X)
    (hi : i ∈ X) : ∃ j ∈ X.erase i, Seats (jGraph v C S T) ((X.erase i).erase j) T := by
  obtain ⟨j, hj, hs⟩ := a.low.expose hi
  exact ⟨j, hj, by rwa [a.bottom] at hs⟩

theorem Network.strong (a : Network v C U S T X)
    (hd : Duet (jGraph v C S T) X i j)
    {p q : I} (hp : p ∈ X) (hq : q ∈ X) (sep : ¬ Parallel (jGraph v C S T) X p q) :
    q ∈ X.erase p ∧ Seats (headS v C U) ((X.erase p).erase q) T := by
  obtain ⟨ne, hs⟩ := a.high.reserve hp hq (hd.high a.low a.high a.enlarge hp hq sep)
  exact ⟨mem_erase.mpr ⟨ne.symm, hq⟩, by rwa [a.top] at hs⟩

/-- An exposed H row can leave at least one prescribed original hole idle. -/
theorem Network.idle (a : Network v C U S T X)
    (hi : i ∈ X) (hj : j ∈ X) (hs : Seats (headS v C U) ((X.erase i).erase j) T)
    (hh : h ∈ X) :
    ∃ r ∈ X.erase h, (r = i ∨ r = j) ∧ Seats (headS v C U) ((X.erase h).erase r) T := by
  have npar := not_parallel_of_seats hs.matchOn
  by_cases hp : Parallel (headS v C U) X h i
  · have hn : ¬ Parallel (headS v C U) X h j :=
      fun h' => npar (a.high.trans hh hp.symm h')
    obtain ⟨ne, hm⟩ := a.high.reserve hh hj hn
    exact ⟨j, mem_erase.mpr ⟨ne.symm, hj⟩, Or.inr rfl, by rwa [a.top] at hm⟩
  obtain ⟨ne, hm⟩ := a.high.reserve hh hi hp
  exact ⟨i, mem_erase.mpr ⟨ne.symm, hi⟩, Or.inl rfl, by rwa [a.top] at hm⟩

#print axioms Network.strong
#print axioms Network.idle
end EFXNPlusFive.FreeHole
