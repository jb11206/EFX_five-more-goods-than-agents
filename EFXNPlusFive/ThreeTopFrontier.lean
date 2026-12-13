import EFXNPlusFive.ThreeTopFinish
import EFXNPlusFive.FlexibleFrontier

/-!
# The static distinct-ticket and flexible entrances meet

The old seats are selected before the hole is opened. All evidence of
the free-hole obstruction is attached to the same physical W. This is
a reduction to a wanted vacancy, not the resolution of later cases.
-/

namespace EFXNPlusFive.FreeHole
open Finset PaidFour ThreeTop

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P : Finset I} {f : I → G}
  {seed W : I → Finset G}

omit [Fintype G] [Fintype I] [DecidableEq I] in
theorem fixed_pure_clear (h : Legal v C P seed W)
    (hc : Quartet.Clear (PureEdge v P seed)) : Quartet.Clear (PureEdge v P W) := by
  intro S hs
  obtain ⟨i,hi,hn⟩ := hc S hs
  refine ⟨i,hi,?_⟩
  intro j hj e
  apply hn j hj
  refine ⟨e.1,e.2.1,?_⟩
  have he := e.2.2
  unfold TwoFlexibleReduction.edge at he
  rwa [h.fixed _ e.1,h.fixed _ e.2.1] at he

theorem marked_start (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (h3 : RankSplit.ThreeEntrance (eligible v C) f univ (univ \ C))
    (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∃ Q X, PaidThree v C Q X ∧ Set.InjOn f (↑Q : Set I) ∧
      Quartet.Clear (PureEdge v Q X) ∧ ∃ s ∈ Q, ∃ P' A, Start v C f X s P' A := by
  obtain ⟨Q,B,u,hp,hinj,_⟩ := RankSplit.three_entrance_marked hv h8 ht h3
  have w := frame_of_seed u hv h8 hp hf ht hinj no no4
  obtain ⟨W,b,e,_⟩ := w.equip no no4
  obtain ⟨X,hX,clean⟩ := e.choose_unblocked
  obtain ⟨_,_,hm,_⟩ := h3
  have rank : Rank v C f := ⟨hf,ht,w.proper,fun Z _ => hm.matchOn.mono (subset_univ Z)⟩
  exact ⟨Q,X,hX.paid,hinj,fixed_pure_clear hX e.clear,
    start_of_unblocked hX.paid rank hv h8 clean no⟩

/-- Either rank entrance gives the same interface for the remaining
vacancy argument. No conclusions for a third rank branch are imported. -/
theorem marked_or_flexible_start (u : PaidThree v C P W)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hr : RankSplit.ThreeEntrance (eligible v C) f univ (univ \ C) ∨
      RankSplit.TwoFlexible (eligible v C) f univ (univ \ C))
    (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∃ Q X, PaidThree v C Q X ∧ ∃ s ∈ Q, ∃ P' A, Start v C f X s P' A := by
  rcases hr with h3|h2
  · obtain ⟨Q,X,h,_,_,hs⟩ := marked_start hv h8 hf ht h3 no no4
    exact ⟨Q,X,h,hs⟩
  obtain ⟨Q,X,h,hs⟩ := flexible_start u hv h8 hf ht h2 no no4
  exact ⟨Q,X,h.paid,hs⟩

end EFXNPlusFive.FreeHole
