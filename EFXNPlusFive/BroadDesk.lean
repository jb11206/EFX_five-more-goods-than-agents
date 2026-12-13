import EFXNPlusFive.BroadTests

/-! Keeping or returning either of two paid packets. All possible heads
of the last triple are paid at the reserve by an explicit alternative
allocation, not by applying an old mixed-pair bound. -/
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


def Triad (v : I → G → ℝ) (R S T : Finset G) (a : I) (α : ℝ) :=
  Face v a α R ∧ Face v a α S ∧ Face v a α T

structure Desk (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I) (B : I → Finset G)
    (c d : G) (p : I → ℕ) (i k j : I) (F : I → ℝ) (R S T : Finset G) : Prop
    extends Twin v C h ρ B c d p i k j where
  firstPaid : Covered v ρ B h i R
  secondPaid : Covered v ρ B h i S
  card : T.card = 3
  sub : T ⊆ C
  outside : h ∉ T
  supply : ∀ g, mark R g + mark S g + mark T g =
    mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g
  sale : Sold v (rows ρ i) F (pairBook B k j R S)
  floor : ∀ a ∈ rows ρ i, old v B a ≤ F a
  heads : ∀ a ∈ rows ρ i, Face v a (F a) T


namespace Desk
variable (s : Desk v C h ρ B c d p i k j F R S T)
include s

theorem swap : Desk v C h ρ B c d p i k j F S R T :=
  ⟨s.toTwin,s.secondPaid,s.firstPaid,s.card,s.sub,s.outside,
    fun g => by have := s.supply g; omega,flip_pair s.kd s.jd s.kj s.sale,s.floor,s.heads⟩

theorem reserve : Face v ρ (v ρ h) T := by
  intro l lt
  by_contra! dear
  have lc := s.sub lt
  have hl : h ≠ l := fun e => s.outside (e.symm ▸ lt)
  have two : (T.erase l).card = 2 := by rw [card_erase_of_mem lt,s.card]
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp two
  have ac := s.sub (mem_of_mem_erase (show a ∈ T.erase l by simp [eq]))
  have bc := s.sub (mem_of_mem_erase (show b ∈ T.erase l by simp [eq]))
  have hi := in_packet s.nn i (show h ∈ ({h,l} : Finset G) by simp)
  have cf {Y : Finset G} (cy : Covered v ρ B h i Y) :
      Stage v ρ i (T.erase l) {h,l} F Y :=
    ⟨fun g gy => (cy.2.1 g gy).trans dear.le,fun g gy => (cy.2.2 g gy).trans hi,
      fun a ad g gy => (cy.1 a (mem_rows.mp ad).1 _ gy).trans (s.floor a ad)⟩
  have ce : Covered v ρ B h i (T.erase l) := by
    rw [eq]; exact s.pair_covered ac bc ab
  refine s.reject2 s.sale ?_ (cf ce) (cf (s.pair_covered s.deck.peak.1 lc hl))
    (cf s.firstPaid) (cf s.secondPaid)
  intro g
  rw [mark_two hl]
  have split := mark_insert (notMem_erase l T) g
  rw [insert_erase lt] at split
  have := s.supply g
  omega

theorem original (a : I) (ad : a ∈ rows ρ i) : Triad v R S T a (F a) :=
  ⟨fun g gy => (s.firstPaid.1 a (mem_rows.mp ad).1 g gy).trans (s.floor a ad),
    fun g gy => (s.secondPaid.1 a (mem_rows.mp ad).1 g gy).trans (s.floor a ad),
    s.heads a ad⟩

theorem positive (paid : Triad v R S T a α) : 0 ≤ α := by
  have hne : T.Nonempty := card_pos.mp (by rw [s.card]; decide)
  obtain ⟨x,hx⟩ := hne
  exact (aggregate s.nn a _).trans (paid.2.2 _ hx)

theorem reserve_all : Triad v R S T ρ (value v ρ {h}) := by
  rw [v_one]
  exact ⟨s.firstPaid.2.1,s.secondPaid.2.1,s.reserve⟩

theorem keep (cr : Face v i (value v i T) R) (cs : Face v i (value v i T) S) : False := by
  refine s.reject2 s.sale (R := {h}) (Y := T) ?_
    (top_stage s.nn (fun a ad => s.positive (s.original a ad))) ?_ ?_ ?_
  · intro g; rw [mark_one]; have := s.supply g; omega
  · exact ⟨s.reserve_all.2.2,Face.own s.nn _ _,s.heads⟩
  · exact ⟨s.reserve_all.1,cr,fun a ad => (s.original a ad).1⟩
  · exact ⟨s.reserve_all.2.1,cs,fun a ad => (s.original a ad).2.1⟩

theorem take_with (cs : Face v i (value v i R) S) (ct : Face v i (value v i R) T)
    (low : Sold v (rows ρ i) H (pairBook B k j T S))
    (enough : ∀ a ∈ rows ρ i, Triad v R S T a (max (H a) (value v a T))) : False := by
  obtain ⟨W,sale,paid⟩ := serve_change (pay := Triad v R S T) s.sale s.original low s.kd
    (by intro a _ ak; by_cases aj : a = j <;> simp [pairBook,aj,ak])
    (by simpa [s.kj] using enough)
  refine s.reject2 sale (R := {h}) (Y := R) ?_
    (top_stage s.nn (fun a ad => s.positive (paid a ad))) ?_ ?_ ?_
  · intro g; rw [mark_one]; have := s.supply g; omega
  · exact ⟨s.reserve_all.1,Face.own s.nn _ _,fun a ad => (paid a ad).1⟩
  · exact ⟨s.reserve_all.2.2,ct,fun a ad => (paid a ad).2.2⟩
  · exact ⟨s.reserve_all.2.1,cs,fun a ad => (paid a ad).2.1⟩

theorem genuine (a : I) (ad : a ∈ rows ρ i) (ha : old v B a ≤ α) :
    Triad v R S T a (max α (value v a T)) :=
  ⟨fun g gy => le_max_of_le_left ((s.firstPaid.1 a (mem_rows.mp ad).1 g gy).trans ha),
    fun g gy => le_max_of_le_left ((s.secondPaid.1 a (mem_rows.mp ad).1 g gy).trans ha),
    Face.of_full s.nn (le_max_right _ _)⟩

theorem take (cs : Face v i (value v i R) S) (ct : Face v i (value v i R) T)
    (low : Tables v ρ i B k j T S) : False :=
  s.take_with cs ct low (fun a ad => s.genuine a ad le_rfl)

theorem take_pick (cs : Face v i (value v i R) S) (ct : Face v i (value v i R) T)
    (kt : Via v ρ B k T) (ks : Via v ρ B k S)
    (pay : ∀ α, value v j S ≤ α → value v j T ≤ α → Face v j α R) : False := by
  let H := Function.update (old v B) j (max (value v j S) (value v j T))
  have weak (a : I) (_ : a ∈ rows ρ i) (aj : a ≠ j) : H a ≤ old v B a := by
    simp [H,aj]
  have low : Sold v (rows ρ i) H (pairBook B k j T S) := by
    rcases le_total (value v j S) (value v j T) with st|ts
    · exact flip_pair s.kd s.jd s.kj (s.one_play ks weak (by simp [H,st]))
    · exact s.one_play kt weak (by simp [H,ts])
  apply s.take_with cs ct low
  intro a ad
  by_cases aj : a = j
  · subst a
    have hs : value v j S ≤ H j := by simp [H]
    exact ⟨pay _ (le_max_of_le_left hs) (le_max_right _ _),
      Face.of_full s.nn (le_max_of_le_left hs),Face.of_full s.nn (le_max_right _ _)⟩
  exact s.genuine a ad (by simp [H,aj])


theorem choose (first : Face v i (value v i R) S → Face v i (value v i R) T → False)
    (second : Face v i (value v i S) R → Face v i (value v i S) T → False) : False := by
  obtain ⟨α,pr,ps,pt,eq⟩ := winner3 (value v i R) (value v i S) (value v i T)
  rcases eq with rfl|rfl|rfl
  · exact first (Face.of_full s.nn ps) (Face.of_full s.nn pt)
  · exact second (Face.of_full s.nn pr) (Face.of_full s.nn pt)
  · exact s.keep (Face.of_full s.nn pr) (Face.of_full s.nn ps)

theorem choose_two (pay : ∀ α, value v i R ≤ α → value v i T ≤ α → Face v i α S)
    (first : Face v i (value v i R) S → Face v i (value v i R) T → False) : False := by
  rcases le_total (value v i R) (value v i T) with rt|tr
  · exact s.keep (Face.of_full s.nn rt) (pay _ rt le_rfl)
  · exact first (pay _ le_rfl tr) (Face.of_full s.nn tr)

end Desk


namespace Twin
variable (s : Twin v C h ρ B c d p i k j)
include s


theorem promote (via : Via v ρ B a Q) (sub : Q ⊆ T) : Via v ρ B a T := by
  obtain ⟨r,⟨rn,gain⟩,ar⟩ := via
  exact ⟨r,⟨rn,gain.trans_le (v_mono v s.nn r sub)⟩,ar⟩

theorem upgrade (sale : Tables v ρ i B k j R S) (sub : R ⊆ T) : Tables v ρ i B k j T S := by
  obtain ⟨σ,fix,pay⟩ := sale
  refine ⟨σ,fix,?_⟩
  intro a ad
  apply (pay a ad).trans
  apply v_mono v s.nn
  by_cases ak : σ a = k
  · rw [ak,pair_at_k s.kj,pair_at_k s.kj]; exact sub
  by_cases aj : σ a = j
  · rw [aj,pair_at_j,pair_at_j]
  rw [pair_other ak aj,pair_other ak aj]

theorem desk (mkt : Board v ρ B i k j U) (view : Shown (rows ρ i) (pairBook B k j R S) U)
    (cr : Covered v ρ B h i R) (cs : Covered v ρ B h i S)
    (lm : l ≠ m) (lq : l ≠ q) (mq : m ≠ q)
    (lc : l ∈ C) (mc : m ∈ C) (qc : q ∈ C) (lh : l ≠ h) (mh : m ≠ h) (qh : q ≠ h)
    (ba : Bills v ρ i U {l,m}) (bb : Bills v ρ i U {l,q}) (bc : Bills v ρ i U {m,q})
    (stock : ∀ g, mark R g + mark S g + mark {l,m,q} g =
      mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g) :
    Desk v C h ρ B c d p i k j (fun a => value v a (U a)) R S {l,m,q} := by
  refine ⟨s,cr,cs,by simp [lm,lq,mq],?_,by simp [lh.symm,mh.symm,qh.symm],stock,
    view.sold (fun _ _ => le_rfl),mkt.paid,?_⟩
  · exact insert_subset lc (insert_subset mc (singleton_subset_iff.mpr qc))
  exact fun a ad => Face.three lm lq mq (ba a ad) (bb a ad) (bc a ad)


end Twin
end EFXNPlusFive.Homogeneous.Broad
