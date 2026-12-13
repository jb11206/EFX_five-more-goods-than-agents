import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Complete EFX with nonnegative additive valuations, on original labelled goods. -/
namespace EFXNPlusFive
open scoped BigOperators

variable {I G : Type*}

/-- An allocation assigns every physical good exactly one owner. -/
abbrev OwnerMap (I G : Type*) := G → I

/-- Additive value on a set of physical goods. -/
def value (v : I → G → ℝ) (i : I) (S : Finset G) : ℝ :=
  ∑ g ∈ S, v i g

noncomputable def bundle [Fintype G] (a : OwnerMap I G) (i : I) : Finset G := by
  classical
  exact Finset.univ.filter (fun g => a g = i)

@[simp] theorem mem_bundle [Fintype G] (a : OwnerMap I G) (i : I) (g : G) :
    g ∈ bundle a i ↔ a g = i := by
  classical
  simp [bundle]

/-- Literal deletion, including goods worth zero to the observer. -/
def LiteralEFX [DecidableEq G] (v : I → G → ℝ) (B : I → Finset G) : Prop :=
  ∀ i j g, g ∈ B j → value v i ((B j).erase g) ≤ value v i (B i)

def IsEFX [Fintype G] [DecidableEq G] (v : I → G → ℝ)
    (a : OwnerMap I G) : Prop :=
  LiteralEFX v (bundle a)

def ExactStatement (I G : Type*) [Fintype I] [Fintype G] [DecidableEq G] : Prop :=
  Nonempty I → Fintype.card G = Fintype.card I + 5 →
    ∀ (v : I → G → ℝ), (∀ i g, 0 ≤ v i g) → ∃ a : OwnerMap I G, IsEFX v a

/-- Assemble a complete labelled owner map from disjoint bundles that cover each good. -/
theorem exists_ownerMap_of_bundles [Fintype G] (B : I → Finset G)
    (hcover : ∀ g, ∃ i, g ∈ B i)
    (huniq : ∀ i j g, g ∈ B i → g ∈ B j → i = j) :
    ∃ a : OwnerMap I G, bundle a = B := by
  classical
  let a : OwnerMap I G := fun g => Classical.choose (hcover g)
  have ha (g : G) : g ∈ B (a g) := Classical.choose_spec (hcover g)
  refine ⟨a, funext (fun i => ?_)⟩
  ext g
  rw [mem_bundle]
  constructor
  · intro h
    simpa [h] using ha g
  · intro h
    exact huniq (a g) i g (ha g) h

theorem exists_efx_of_bundles [Fintype G] [DecidableEq G] (v : I → G → ℝ)
    (B : I → Finset G) (hcover : ∀ g, ∃ i, g ∈ B i)
    (huniq : ∀ i j g, g ∈ B i → g ∈ B j → i = j)
    (hefx : LiteralEFX v B) : ∃ a : OwnerMap I G, IsEFX v a := by
  obtain ⟨a, ha⟩ := exists_ownerMap_of_bundles B hcover huniq
  exact ⟨a, by simpa only [IsEFX, ha] using hefx⟩

#print axioms exists_efx_of_bundles
end EFXNPlusFive
