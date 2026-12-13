import EFXNPlusFive.FreeHoleDouble
import EFXNPlusFive.FreeHoleQuartet
import EFXNPlusFive.TwoTicketUnblocked

/-!
# The joined two-top vacancy frontier

The capped choice, initial omission, off-hole maximisation, quartet test and
double-triple rule all refer to the same placement W. A first wanted triple
is a necessary consequence under the two exclusions, not a completion.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops TwoFlexibleReduction VacantMenu

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
   {v : I → G → ℝ} {C : Finset G} {s r : I} {f : I → G}
   {P E : Finset I} {W A : I → Finset G}

structure Rank (v : I → G → ℝ) (C : Finset G) (f : I → G) : Prop where
  mark : ∀ i, f i ∈ C
  top : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i)
  proper : ∀ Z : Finset I, Z ≠ univ → Z.card ≤ (Z.biUnion (eligible v C)).card + 2
  augment : ∀ Z : Finset I, Z ≠ univ → MatchOn (withTop (eligible v C) f) Z

theorem rank_flexible (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hflex : RankSplit.TwoFlexible (eligible v C) f univ (univ \ C)) : Rank v C f := by
  refine ⟨hf, ht, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨h1, h2⟩ := flexible_bound hflex hZ
    omega
  · intro Z hZ
    obtain ⟨i, hi, hout⟩ := (ssubset_iff_of_subset (subset_univ Z)).mp
      (ssubset_of_subset_of_ne (subset_univ Z) hZ)
    exact (hflex.2 i hi).matchOn.mono (subset_erase.mpr ⟨subset_univ _, hout⟩)

theorem rank_marked (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (h3 : RankSplit.ThreeEntrance (eligible v C) f univ (univ \ C))
    (u : PaidThree v C P W) (hv : ∀ i g, 0 ≤ v i g)
    (hp : ∀ i ∈ P, (W i).card = 2)
    {x : G} (hx : x ∈ C) (hfree : ∀ i, x ∉ W i)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) : Rank v C f := by
  obtain ⟨_, _, hm, _⟩ := h3
  exact ⟨hf, ht, fun _ hz => u.proper_defect_two hv no no4 hx hfree (Or.inr hp) hz,
    fun Z _ => hm.matchOn.mono (subset_univ Z)⟩

def Unblocked (v : I → G → ℝ) (C : Finset G) (f : I → G) (W : I → Finset G) : Prop :=
  ∀ Z X Y, ¬ Blocked v C f W Z X Y

theorem Unblocked.double (h : Unblocked v C f W)
    (rank : Rank v C f) (hv : ∀ i g, 0 ≤ v i g)
    (a : Double C s r E A)
    (paid : ∀ i, i ≠ s → Dual v C (A s) (A r) i (A i))
    (alt : Seats (dualSlots v C s r A) (univ.erase s) (univ.erase r))
    (wa : ∃ i, value v i (W i) < value v i (A s))
    (wb : ∃ i, value v i (W i) < value v i (A r)) :
    ∃ m : OwnerMap I G, IsEFX v m := by
  by_contra no
  obtain ⟨Z, hb⟩ := a.blocked_of_second hv rank.mark rank.top no paid alt wa wb
  exact h Z _ _ hb

structure Start (v : I → G → ℝ) (C : Finset G) (f : I → G) (W : I → Finset G)
    (s : I) (P : Finset I) (A : I → Finset G) : Prop where
  rank : Rank v C f
  old : ∀ i g, g ∈ C → v i g ≤ value v i (W i)
  clean : Unblocked v C f W
  choice : Chosen v C W s P A
  clear : Quartet.Clear (FreeHole.edge v s A)
  wanted : ∃ i, i ≠ s ∧ ∃ g ∈ A s, value v i (A i) < value v i ((A s).erase g)

theorem start_of_unblocked (u : PaidThree v C P W) (rank : Rank v C f)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8) (clean : Unblocked v C f W)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) :
    ∃ s ∈ P, ∃ P' A, Start v C f W s P' A := by
  obtain ⟨s, hs, P', A, choice, hclear⟩ := choose u hv h8 no
  exact ⟨s, hs, P', A, rank, u.paid, clean, choice, hclear,
    choice.wanted hv rank.mark rank.top rank.proper rank.augment u.paid no⟩

theorem flexible_start (u : PaidThree v C P W)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hflex : RankSplit.TwoFlexible (eligible v C) f univ (univ \ C))
    (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∃ Q X, Selected v C (C \ univ.image f) Q X ∧
      ∃ s ∈ Q, ∃ P' A, Start v C f X s P' A := by
  obtain ⟨Q, X, h, _, clean⟩ := choose_unblocked u hv h8 hf ht hflex no no4
  exact ⟨Q, X, h, start_of_unblocked h.paid (rank_flexible hf ht hflex) hv h8 clean no⟩

#print axioms rank_flexible
#print axioms rank_marked
#print axioms Unblocked.double
#print axioms flexible_start
end EFXNPlusFive.FreeHole
