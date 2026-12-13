import EFXNPlusFive.BroadUSMenu
import EFXNPlusFive.BroadReturn

/-! The remaining two mixed articles. Market maximality pays all
four deletions of the residual quartet. If the original buyer needs
the pad, the paid sale is changed at one slot, with the quartet
itself covering every raised price. -/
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



namespace Sheet
variable (s : Sheet v C h ρ B c d p i k j u b x y f z)
include s


theorem square (t : value v a {x,y,b} ≤ α) (u' : value v a {x,y,z} ≤ α)
    (v' : value v a {x,b,z} ≤ α) (w : value v a {y,b,z} ≤ α) :
    Face v a α {x,y,b,z} := by
  intro g hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · simpa [s.xy,s.bx.symm,s.xz] using w
  · simpa [erase_insert_of_ne s.xy,s.by'.symm,s.yz] using v'
  · simpa [erase_insert_of_ne s.bx.symm,erase_insert_of_ne s.by'.symm,s.bz] using u'
  · simpa [erase_insert_of_ne s.xz,erase_insert_of_ne s.yz,erase_insert_of_ne s.bz] using t

theorem square_stock (g : G) :
    mark {x,y,b,z} g + mark {f,c} g + mark {u,d} g =
      mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g := by
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.fc,
    mark_two s.ud,mark_insert (by simp [s.xy,s.bx.symm,s.xz]),
    mark_three s.by'.symm s.yz s.bz]
  omega

theorem square_start (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Triad v {x,y,b,z} {f,c} {u,d} i (old v B i) := by
  have lo := s.deck.paid i h s.deck.peak.1
  have paid := s.square s.billT.low.le s.billU.low.le
    (s.billS up fk).low.le (s.swap.billS up fk).low.le
  exact triad_mono ⟨paid,s.coverK.2.2,s.coverP.2.2⟩ lo

theorem square_top (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Triad v {x,y,b,z} {f,c} {u,d} ρ (v ρ h) :=
  ⟨s.square s.billT.cheap.le s.billU.cheap.le
    (s.billS up fk).cheap.le (s.swap.billS up fk).cheap.le,
    s.coverK.2.1,s.coverP.2.1⟩

theorem square_paid (mkt : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {f,c} {u,d}) U)
    (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) (a : I) (ad : a ∈ rows ρ i) :
    Face v a (value v a (U a)) {x,y,b,z} :=
  s.square (s.testKPT mkt view up fk a ad) (s.testKPU mkt view up fk a ad)
    (s.testKPS mkt view up fk a ad) (s.swap.testKPS mkt view up fk a ad)

theorem square_k : Via v ρ B k {x,y,b,z} := by
  have sub : B k ⊆ ({x,y,b,z} : Finset G) := by
    rw [s.Xk]
    exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
  have ne : B k ≠ ({x,y,b,z} : Finset G) := by
    intro eq
    have bm : b ∈ B k := by simp [eq]
    exact s.ik (s.deck.distinct s.bi bm)
  exact ⟨k,⟨s.knr,lt_of_le_of_ne (v_mono v s.nn _ sub) (fun e => ne (s.gen _ e))⟩,.refl⟩

theorem square_sale (mkt : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {f,c} {u,d}) U)
    (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Served v (rows ρ i) (pairBook B k j {x,y,b,z} {u,d})
      (fun a α => old v B a ≤ α ∧ Face v a α {x,y,b,z}) := by
  have low := s.pair_play s.square_k (up.via s.clear s.onlyP) (Or.inr (s.onlyP.ban s.srcK s.kj))
  have sale : Sold v (rows ρ i) (fun a => value v a (U a)) (pairBook B k j {f,c} {u,d}) :=
    view.sold (fun _ _ => le_rfl)
  refine serve_change sale (fun a ad => ⟨mkt.paid _ ad,s.square_paid mkt view up fk _ ad⟩)
    low s.kd ?_ ?_
  · intro a _ ak; by_cases aj : a = j <;> simp [pairBook,ak,aj]
  intro a _
  rw [pair_at_k s.kj]
  exact ⟨le_max_left _ _,Face.of_full s.nn (le_max_right _ _)⟩

theorem endpoint (offer : PhysicalOffer v C h ρ B c i k l t) :
    Triad v {x,y,b,z} {f,c} {u,d} t (value v t {x,y,b,z}) ∨
    Triad v {f,c} {x,y,b,z} {u,d} t (value v t {f,c}) := by
  have mem : l ∈ ({x,y,b,z} : Finset G) := by
    have lk := offer.req.1
    rw [s.Xk,mem_insert,mem_singleton] at lk
    rcases lk with rfl|rfl <;> simp
  have arm := in_packet s.nn t mem
  have fk := (offer.beats_foreign s.toCycleFrame s.srcJ s.kj.symm s.fj).le.trans arm
  have uk := (offer.beats_foreign s.toCycleFrame s.srcI s.ik s.ui).le.trans arm
  have dk := (offer.beats_pad s.toCycleFrame).le.trans arm
  have p := Face.two s.ud uk dk
  rcases le_total (v t c) (value v t {x,y,b,z}) with cheap|dear
  · exact Or.inl ⟨Face.own s.nn _ _,Face.two s.fc fk cheap,p⟩
  · have big := dear.trans (in_packet s.nn _ (show c ∈ ({f,c} : Finset G) by simp))
    exact Or.inr ⟨Face.own s.nn _ _,Face.of_full s.nn big,p.mono big⟩

theorem banKP (mkt : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {f,c} {u,d}) U) : False := by
  obtain ⟨fk,up,_⟩ := s.two_info (view.sold mkt.paid) s.novelK s.novelP
  obtain ⟨l,t,offer⟩ := s.toCycleFrame.offer
  have nk := offer.avoids s.srcK s.ik.symm
  have nj := offer.avoids s.srcJ s.ij.symm
  have ini := s.square_start up fk
  have res := s.square_top up fk
  have caps {α : ℝ} (a : I) (ad : a ∈ rows ρ i) (ha : old v B a ≤ α) :
      Face v a α {f,c} ∧ Face v a α {u,d} :=
    ⟨fun g gm => (s.coverK.1 _ (mem_rows.mp ad).1 g gm).trans ha,
      fun g gm => (s.coverP.1 _ (mem_rows.mp ad).1 g gm).trans ha⟩
  rcases s.endpoint offer with left|right
  · have sale : Sold v (rows ρ i) (fun a => value v a (U a)) (pairBook B k j {f,c} {u,d}) :=
      view.sold (fun _ _ => le_rfl)
    exact return_path s.deck s.hc s.nn s.no s.gen s.clear s.srcI s.srcK s.srcJ s.ik s.ij s.kj
      offer.path nk nj sale mkt.paid s.square_stock ini res left (fun a ad =>
        ⟨s.square_paid mkt view up fk a ad,caps a ad (mkt.paid a ad)⟩)
  obtain ⟨F,sale,paid⟩ := s.square_sale mkt view up fk
  refine return_path s.deck s.hc s.nn s.no s.gen s.clear s.srcI s.srcK s.srcJ s.ik s.ij s.kj
    offer.path nk nj sale (fun a ad => (paid a ad).1) ?_
    ⟨ini.2.1,ini.1,ini.2.2⟩ ⟨res.2.1,res.1,res.2.2⟩ right ?_
  · intro g; have := s.square_stock g; omega
  intro a ad
  obtain ⟨wa,qa⟩ := paid a ad
  have ca := caps a ad wa
  exact ⟨ca.1,qa,ca.2⟩


end Sheet
end EFXNPlusFive.Homogeneous.Broad
