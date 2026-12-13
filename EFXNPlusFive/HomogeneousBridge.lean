import EFXNPlusFive.SupportMenu
import EFXNPlusFive.HomogeneousRemount

/-!
# Only a homogeneous pure deficiency can remain after a paid four-pair start

All labels and inequalities in this bridge belong to the original instance.
The first lemma works with every specified choice of tied maxima.
-/
namespace EFXNPlusFive.Homogeneous
open Finset

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P : Finset I} {B : I → Finset G}

/-- A cut with the very same selected top labels. -/
theorem cut_of_failure (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬ ∃ a : OwnerMap I G, IsEFX v a)
    {f : I → G} (hf : ∀ i, Top v C i (f i)) :
    ∃ D h, Cut v C D h ∧ ∀ i ∈ D, f i = h := by
  classical
  by_contra hnone
  apply no
  apply Support.paid_four_of_homogeneous_bound s nn hex
    (fun i => (hf i).1) (fun i => (hf i).2)
  intro D _ hcard
  by_contra hbad
  have hdef : (D.biUnion (PaidFour.eligible v C)).card + 2 ≤ D.card := by omega
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < D.card by omega)
  have hi : D.image f = {f r} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_image_of_mem f hr)) (by rw [card_singleton]; exact hcard)
  have same (i : I) (h : i ∈ D) : f i = f r :=
    mem_singleton.mp (hi ▸ mem_image_of_mem f h)
  apply hnone
  exact ⟨D,f r,⟨fun i h => same i h ▸ hf i,hdef⟩,same⟩

/-- No top designation is required at the entrance. -/
theorem cut_or_complete (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5) :
    (∃ a : OwnerMap I G, IsEFX v a) ∨
    ∃ f : I → G, ∃ D h, (∀ i, Top v C i (f i)) ∧ Cut v C D h ∧ ∀ i ∈ D, f i = h := by
  classical
  by_cases done : ∃ a : OwnerMap I G, IsEFX v a
  · exact .inl done
  have hC : C.Nonempty := card_pos.mp (by rw [s.card_active hex]; decide)
  have chooseTop (i : I) : ∃ g, Top v C i g := exists_max_image C (v i) hC
  choose f hf using chooseTop
  obtain ⟨D,h,cut,same⟩ := cut_of_failure s nn hex done hf
  exact .inr ⟨f,D,h,hf,cut,same⟩

/-- Final original-price handoff: the reserve is constructed from the
actual paid-four-pair entrance, even when the active tops have ties. -/
theorem paid_four_or_cut_reserve (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5) :
    (∃ a : OwnerMap I G, IsEFX v a) ∨ ∃ E a, Cut v C E a ∧ HasReserve v C a := by
  classical
  by_cases no : ∃ a : OwnerMap I G, IsEFX v a
  · exact .inl no
  obtain ⟨_,D,h,_,d,_⟩ := (cut_or_complete s nn hex).resolve_left no
  exact .inr (from_cut s nn hex no d)

/-- The two actual reserve shapes; no assumed common top or cut. -/
theorem paid_four_frontier [DecidableEq I] (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5) :
    (∃ a : OwnerMap I G, IsEFX v a) ∨
    ∃ E a ρ Q A, Cut v C E a ∧ Reserve v C a ρ Q A ∧
      ((lowRows v C Q a).card ≤ 1 ∨ Protected v C E a ρ Q A) := by
  classical
  rcases cut_or_complete s nn hex with done|⟨_,_,_,_,d,_⟩
  · exact .inl done
  exact actual_reserve s nn hex d

#print axioms paid_four_or_cut_reserve
#print axioms paid_four_frontier
#print axioms cut_of_failure
#print axioms cut_or_complete
end EFXNPlusFive.Homogeneous

