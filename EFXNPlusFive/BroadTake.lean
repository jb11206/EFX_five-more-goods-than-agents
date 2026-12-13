import EFXNPlusFive.BroadLoad

/-! Direct closure of an overload once the initial row chooses its
packet. The secondary chooser need not recover its incumbent value:
it need only pay *all* four deletion bills. -/
namespace EFXNPlusFive.Homogeneous.Broad
open Finset Quartet Exchange Single
open ProtectedStop (PairSource Sole CycleFrame Cycle PhysicalOffer Offered BroadFrame
  source_only three_charged_rows high_cone named_pair walk_away)

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}
  {D L : Finset I} {F H : I → ℝ} {U V A : I → Finset G} {S Z : Finset G}
  {σ : Equiv.Perm I} {α β : ℝ}


theorem four_positive (nn : ∀ a g, 0 ≤ v a g) (ok : Four v R S T {q,l} a α) :
    0 ≤ α := (aggregate nn a _).trans (ok.2.2.2 q (by simp))

theorem top_stage (nn : ∀ a g, 0 ≤ v a g) (paid : ∀ a ∈ rows ρ i, 0 ≤ F a) :
    Stage v ρ i {h} Y F {h} :=
  ⟨Face.one (aggregate nn _ _) _,Face.one (aggregate nn _ _) _,
    fun a ad => Face.one (paid a ad) _⟩


namespace Load
variable (s : Load v C h ρ B c d p i k j r q l R S T)
include s

theorem cheap : v ρ q ≤ v ρ h := by
  by_contra! dear
  have hh : v ρ h ≤ value v ρ {q} := by rw [v_one]; exact dear.le
  have hi := in_packet s.nn i (show h ∈ ({h,l} : Finset G) by simp)
  let F := fun a => max (old v B a) (v a q)
  have cf {Y : Finset G} (cy : Covered v ρ B h i Y) : Stage v ρ i {q} {h,l} F Y :=
    ⟨fun g gy => (cy.2.1 g gy).trans hh,fun g gy => (cy.2.2 g gy).trans hi,
      fun a ad g gy => le_max_of_le_left (cy.1 a (mem_rows.mp ad).1 _ gy)⟩
  refine s.reject3 s.rd s.rk s.rj s.sale ?_ ?_ ?_ (cf s.firstPaid) (cf s.secondPaid)
    (cf s.thirdPaid)
  · intro g
    rw [s.rq,mark_one,mark_two s.lh.symm]
    have := s.supply g
    omega
  · exact ⟨Face.one (aggregate s.nn _ _) _,Face.one (aggregate s.nn _ _) _,
      fun a _ => Face.one (le_max_of_le_right (s.nn a q)) _⟩
  · exact ⟨Face.two s.lh.symm hh ((s.deck.peak.2 _ s.lC).trans hh),Face.own s.nn _ _,
      fun a _ => Face.two s.lh.symm (le_max_of_le_left (s.deck.paid a h s.deck.peak.1))
        (le_max_of_le_left (s.deck.paid a l s.lC))⟩

theorem reserve : Four v R S T {q,l} ρ (value v ρ {h}) := by
  rw [v_one]
  exact ⟨s.firstPaid.2.1,s.secondPaid.2.1,s.thirdPaid.2.1,
    Face.two s.ql s.cheap (s.deck.peak.2 l s.lC)⟩

theorem floor (a : I) (ad : a ∈ rows ρ i) (wa : old v B a ≤ α) (qa : v a q ≤ α) :
    Four v R S T {q,l} a α := by
  have an := (mem_rows.mp ad).1
  have cf {Y : Finset G} (cy : Covered v ρ B h i Y) : Face v a α Y :=
    fun g gy => (cy.1 a an _ gy).trans wa
  exact ⟨cf s.firstPaid,cf s.secondPaid,cf s.thirdPaid,Face.two s.ql qa
    ((s.deck.paid a l s.lC).trans wa)⟩

theorem keep (gi : Four v R S T {q,l} i (value v i {q,l})) : False := by
  let F := fun a => max (old v B a) (v a q)
  have paid (a : I) (ad : a ∈ rows ρ i) : Four v R S T {q,l} a (F a) :=
    s.floor a ad (le_max_left _ _) (le_max_right _ _)
  refine s.reject3 s.rd s.rk s.rj s.sale (R := {h}) (Y := {q,l}) ?_ (top_stage s.nn (fun a ad =>
    four_positive s.nn (paid a ad))) ?_ ?_ ?_ ?_
  · intro g
    rw [s.rq,mark_one,mark_one,mark_two s.ql]
    have := s.supply g
    omega
  · exact ⟨s.reserve.2.2.2,gi.2.2.2,fun a ad => (paid a ad).2.2.2⟩
  · exact ⟨s.reserve.1,gi.1,fun a ad => (paid a ad).1⟩
  · exact ⟨s.reserve.2.1,gi.2.1,fun a ad => (paid a ad).2.1⟩
  · exact ⟨s.reserve.2.2.1,gi.2.2.1,fun a ad => (paid a ad).2.2.1⟩

theorem take_with (gi : Four v R S T {q,l} i (value v i R))
    (low : Sold v (rows ρ i) H (pairBook B k j S T))
    (enough : ∀ a ∈ rows ρ i, Four v R S T {q,l} a (max (H a) (value v a {q,l}))) :
    False := by
  have stock : B r ⊆ ({q,l} : Finset G) := by simp [s.rq]
  obtain ⟨F,sale,paid⟩ := serve_change (pay := Four v R S T {q,l}) s.cycle.sale
    (fun a ad => s.floor a ad (le_max_left _ _) (le_max_right _ _))
    (s.add_release low s.rk s.rj stock) s.rd
    (fun a _ ar => by simp [extra,ar]) (by simpa [extra] using enough)
  refine s.reject3 s.rd s.rk s.rj sale (R := {h}) (Y := R) ?_ (top_stage s.nn (fun a ad =>
    four_positive s.nn (paid a ad))) ?_ ?_ ?_ ?_
  · intro g
    rw [s.rq,mark_one,mark_one,mark_two s.ql]
    have := s.supply g
    omega
  · exact ⟨s.reserve.1,gi.1,fun a ad => (paid a ad).1⟩
  · exact ⟨s.reserve.2.1,gi.2.1,fun a ad => (paid a ad).2.1⟩
  · exact ⟨s.reserve.2.2.1,gi.2.2.1,fun a ad => (paid a ad).2.2.1⟩
  · exact ⟨s.reserve.2.2.2,gi.2.2.2,fun a ad => (paid a ad).2.2.2⟩

theorem take (gi : Four v R S T {q,l} i (value v i R))
    (low : Tables v ρ i B k j S T) : False :=
  s.take_with gi low (fun a ad => s.floor a ad (le_max_left _ _)
    (le_max_of_le_right (in_packet s.nn _ (by simp))))

theorem take_pick (gi : Four v R S T {q,l} i (value v i R))
    (ks : Via v ρ B k S) (kt : Via v ρ B k T)
    (pay : ∀ α, value v j S ≤ α → value v j T ≤ α → value v j {q,l} ≤ α → Face v j α R) :
    False := by
  let H := Function.update (old v B) j (max (value v j S) (value v j T))
  have weak (a : I) (_ : a ∈ rows ρ i) (aj : a ≠ j) : H a ≤ old v B a := by
    simp [H,aj]
  have low : Sold v (rows ρ i) H (pairBook B k j S T) := by
    rcases le_total (value v j S) (value v j T) with st|ts
    · exact s.one_play ks weak (by simp [H,st])
    · exact flip_pair s.kd s.jd s.kj (s.one_play kt weak (by simp [H,ts]))
  apply s.take_with gi low
  intro a ad
  by_cases aj : a = j
  · subst a
    have hs : value v j S ≤ H j := by simp [H]
    have ht : value v j T ≤ H j := by simp [H]
    exact ⟨pay _ (le_max_of_le_left hs) (le_max_of_le_left ht) (le_max_right _ _),
      Face.of_full s.nn (le_max_of_le_left hs),Face.of_full s.nn (le_max_of_le_left ht),
      Face.of_full s.nn (le_max_right _ _)⟩
  apply s.floor a ad
  · exact le_max_of_le_left (by simp [H,aj])
  exact le_max_of_le_right (in_packet s.nn _ (by simp))

end Load
end EFXNPlusFive.Homogeneous.Broad
