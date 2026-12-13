import EFXNPlusFive.PacketInventory
import EFXNPlusFive.PairFill
import EFXNPlusFive.PaidBounds
import EFXNPlusFive.ArbitraryVacancy

/-!
# Local two-top obstruction from an actual vacant packet menu

No complete allocation implies a failed matching on each closed side.
The packet and pure-label matchings in the proof are over physical goods;
the augmented matching is required to retain every available pure label.
-/

namespace EFXNPlusFive

open Finset Matching TwoTops PaidFour

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {s : I} {B : I → Finset G}
  {Z D : Finset I} {f : I → G}

namespace VacantMenu

/-- A full matching in the closed side's pure-plus-top graph gives
an actual complete literal EFX allocation. -/
theorem ClosedSide.complete (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) (b : Bounds (eligible v C) f univ) (hc : C.card = 9)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hm : MatchOn (withTop (eligible v C) f) Z) :
    ∃ q : OwnerMap I G, IsEFX v q := by
  have hseed : Seats (withTop (eligible v C) f) (singles B s Z) (Z.biUnion (eligible v C)) := by
    obtain ⟨g,hg,he,hr⟩ := h.pure_seats a hv
    exact ⟨g,hg,fun i => mem_insert_of_mem (he i),hr⟩
  obtain ⟨P,hP,hseat⟩ := hm.extend_seats hseed ((singles_sub B s Z).trans (erase_subset s Z))
  obtain ⟨e,he,hp⟩ := h.exists_release a hv b hc
  have hin := pair_fill hv hf ht hseat
    (hseat.packets_subset.trans (h.pool_sub a hv hf ht e)) (h.pool_size a hv he hp)
    hP (h.pool_heads a hv hp) (fun _ hi _ hh => h.covers hv hi hh)
  have hout := a.filled_of_seats hv (h.release_rows a (Subset.refl Z) h.hole he)
  exact a.join hin hout

theorem ClosedSide.localFailure (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) (b : Bounds (eligible v C) f univ) (hc : C.card = 9)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (no : ¬ ∃ q : OwnerMap I G, IsEFX v q) :
    LocalFailure (eligible v C) f univ s :=
  localFailure_of_matching h.proper h.hole
    (fun hm => no (h.complete a hv b hc hf ht hm)) (h.pure_seats a hv).matchOn
    (h.pair_count a hv b)

/-- This stronger form keeps the minimal block inside the *given* closed
side. The containment matters when an exterior packet is released later. -/
theorem ClosedSide.block (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) (b : Bounds (eligible v C) f univ) (hc : C.card = 9)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (no : ¬ ∃ q : OwnerMap I G, IsEFX v q) :
    ∃ D ⊆ Z, s ∈ D ∧ Block (eligible v C) f univ D := by
  classical
  let N := withTop (eligible v C) f
  let bad := Z.powerset.filter fun D => (D.biUnion N).card < D.card
  have hne : bad.Nonempty := by
    rcases matchOn_or_violation N Z with hm | ⟨Y,hY,hy⟩
    · exact (no (h.complete a hv b hc hf ht hm)).elim
    · exact ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr hY,hy⟩⟩
  obtain ⟨D,hD,hmin⟩ := exists_min_image bad Finset.card hne
  obtain ⟨hp,hshort⟩ := mem_filter.mp hD
  have hzD := mem_powerset.mp hp
  have hb : Block (eligible v C) f univ D := by
    refine ⟨⟨subset_univ _,fun h' => h.proper.2 (h'.trans hzD)⟩,hshort,?_⟩
    intro Y hy
    by_contra! hyshort
    exact (not_lt_of_ge (hmin Y (mem_filter.mpr
      ⟨mem_powerset.mpr (hy.1.trans hzD),hyshort⟩))) (card_lt_card hy)
  refine ⟨D,hzD,?_,hb⟩
  by_contra hs
  have h2 := pure_bound_of_matching (X := Z.erase s) (h.pure_seats a hv).matchOn
    (h.pair_count a hv b) (subset_erase.mpr ⟨hzD,hs⟩)
  have := (hb.shape b).1
  omega

end VacantMenu

namespace PaidFour

variable {P : Finset I} {W : I → Finset G} (h : PaidFour v C P W)
include h

/-- Each vacancy has its own actual supported menu and cut. The minimal
violation may be a strict subset of the closed side. -/
theorem menu_block (hv : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬ ∃ q : OwnerMap I G, IsEFX v q)
    (b : Bounds (eligible v C) f univ)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i)) (s : I) :
    ∃ Z D A, VacantMenu v C s A ∧
      ((A s).card = 3 → ∃ i Q, Q ⊆ A s ∧ Q.card = 2 ∧
        ∀ g ∈ C, v i g ≤ value v i Q) ∧
      VacantMenu.ClosedSide v C s A Z ∧ D ⊆ Z ∧ s ∈ D ∧
      Block (eligible v C) f univ D := by
  obtain ⟨A,ha,_,hsupport⟩ := h.select_menu_any hv hex no s
  obtain ⟨Z,hz⟩ := ha.exists_closedSide hv no
  obtain ⟨D,hd,hs,hblock⟩ := hz.block ha hv b (h.card_active hex) hf ht no
  exact ⟨Z,D,A,ha,hsupport,hz,hd,hs,hblock⟩

/-- Consequences of the paid placement at original nonnegative prices.
The homogeneous-top bound is a separate input to this theorem. -/
theorem two_top_obstruction (hv : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬ ∃ q : OwnerMap I G, IsEFX v q)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hom : ∀ Y ⊆ (univ : Finset I), (Y.image f).card ≤ 1 →
      Y.card ≤ (Y.biUnion (eligible v C)).card + 1) :
    (univ.image f).card = 2 ∧
    HasRank (withTop (eligible v C) f) univ (Fintype.card I - 2) ∧
    ∀ s : I, ∃ r ∈ univ.erase s,
      Seats (withTop (eligible v C) f) ((univ.erase s).erase r)
        ((univ \ C) ∪ univ.image f) := by
  have b := h.bounds hv hex no hf hom
  have localFail (s : I) (_ : s ∈ univ) : LocalFailure (eligible v C) f univ s := by
    obtain ⟨A,ha,_⟩ := h.select_menu_any hv hex no s
    obtain ⟨Z,hz⟩ := ha.exists_closedSide hv no
    exact hz.localFailure ha hv b (h.card_active hex) hf ht no
  obtain ⟨h2,hr,hvac,_⟩ := TwoTops.obstruction b localFail
  rw [card_univ] at hr
  rw [h.eligible_all] at hvac
  exact ⟨h2,hr,fun i => hvac i (mem_univ _)⟩

end PaidFour

end EFXNPlusFive
