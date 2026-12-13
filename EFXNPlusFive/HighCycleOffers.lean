import EFXNPlusFive.ProtectedCross
import EFXNPlusFive.ProtectedFloor

/-! Physical claims on the two-colour cycle. No assumption is made on
the relative price of h at a paired holder or at a nonbidding row. -/

namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet
set_option linter.unusedSectionVars false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t u w : I} {B : I → Finset G}
  {h c d x y z e f g : G} {p : I → ℕ}

/-- Fixed stock, order and three real paired sources in cyclic order. -/
structure CycleFrame (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I) (B : I → Finset G)
    (c d : G) (p : I → ℕ) (i k j : I) : Prop where
  deck : Deck v C h ρ B c d
  opt : Optimal v C h ρ B p
  pr : Priority v C h p
  nn : ∀ a g, 0 ≤ v a g
  no : ¬∃ A : OwnerMap I G, IsEFX v A
  hc : C.card = 9
  tri : Cycle v ρ B c d i k j
  ik : i ≠ k
  ij : i ≠ j
  kj : k ≠ j

/-- An actual request records its physical arm, its actual buyer and
the unique source of every path to that buyer. -/
structure PhysicalOffer (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I) (B : I → Finset G)
    (c : G) (i k : I) (x : G) (t : I) : Prop where
  src : PairSource v ρ B i
  dst : PairSource v ρ B k
  tn : t ≠ ρ
  path : Walk (Edge v ρ B) i t
  req : Request v B c x k t
  high : Top v C t h
  bare : ∃ q, q ∉ C ∧ B t = {q}
  only : ∀ r, r ≠ ρ → Source v ρ B r → Walk (Edge v ρ B) r t → r = i

namespace CycleFrame
variable (s : CycleFrame v C h ρ B c d p i k j)
include s

theorem flip : CycleFrame v C h ρ B d c p i k j :=
  ⟨s.deck.flip,s.opt,s.pr,s.nn,s.no,s.hc,s.tri.flip,s.ik,s.ij,s.kj⟩

theorem rotate : CycleFrame v C h ρ B c d p k j i :=
  ⟨s.deck,s.opt,s.pr,s.nn,s.no,s.hc,s.tri.rotate,s.kj,s.ik.symm,s.ij.symm⟩

theorem first : PairSource v ρ B i := (s.tri false).1.1
theorem middle : PairSource v ρ B k := (s.tri false).2.1.1
theorem last : PairSource v ρ B j := (s.tri false).2.2.1

theorem roots (rs : PairSource v ρ B r) : r = i ∨ r = k ∨ r = j := by
  have hr := mem_sources.mpr rs
  rw [cycle_sources s.deck s.hc s.tri s.ik s.ij s.kj,
    mem_insert,mem_insert,mem_singleton] at hr
  exact hr

theorem outside (rn : r ≠ ρ) (ri : r ≠ i) (rk : r ≠ k) (rj : r ≠ j) :
    ∃ q, q ∉ C ∧ B r = {q} := by
  rcases s.deck.form r rn with H|H
  · exact H
  have hr : r ∈ chargedRows C B := mem_chargedRows.mpr H.2
  rw [three_charged_rows s.deck s.hc s.first s.middle s.last s.ik s.ij s.kj,
    mem_insert,mem_insert,mem_insert,mem_singleton] at hr
  exact (rn (((hr.resolve_left ri).resolve_left rk).resolve_left rj)).elim

theorem witness (tn : t ≠ ρ) (req : Request v B c x k t) :
    PhysicalOffer v C h ρ B c i k x t := by
  obtain ⟨hi,ba,bar⟩ := actual_high_bare s.deck s.opt s.pr s.nn s.no s.hc s.tri
    s.ik s.ij s.kj s.middle tn req
  have only (a : I) (an : a ≠ ρ) (src : Source v ρ B a)
      (path : Walk (Edge v ρ B) a t) : a = i := by
    have asrc : PairSource v ρ B a := by
      rcases s.deck.form _ an with ⟨q,qc,eq⟩|H
      · exact (bar a q an src eq qc path).elim
      · exact ⟨an,src,H.1⟩
    let E (l : Bool) := Mixed v ρ B (if l then d else c)
    have order (l : Bool) : E l i k ∧ E l j i ∧ E l k j :=
      ⟨(s.tri l).1,(s.tri l).2.2,(s.tri l).2.1⟩
    exact only_origin (two_colour s.deck s.opt s.hc) order false
      (show E false a k from ⟨asrc,s.middle,x,t,tn,path,req⟩)
  obtain ⟨r,rn,rs,path⟩ := ordinary_origin (s.opt.clear s.deck) tn
  rw [only r rn rs path] at path
  exact ⟨s.first,s.middle,tn,path,req,hi,ba,only⟩

theorem offer : ∃ x t, PhysicalOffer v C h ρ B c i k x t := by
  obtain ⟨_,_,x,t,tn,_,req⟩ : Mixed v ρ B c i k := (s.tri false).1
  exact ⟨x,t,s.witness tn req⟩

end CycleFrame

namespace PhysicalOffer
variable (a : PhysicalOffer v C h ρ B c i k x t)
include a

theorem avoids (rs : PairSource v ρ B r) (ri : r ≠ i) :
    ¬ Walk (Edge v ρ B) r t := fun w => ri (a.only r rs.1 rs.2.1 w)

theorem unpaid_elsewhere (rs : PairSource v ρ B r) (ri : r ≠ i)
    (walk : Walk (Edge v ρ B) r u) (un : u ≠ ρ)
    (s : CycleFrame v C h ρ B c d p i k j) :
    value v u {x,c} ≤ value v u (B u) := by
  by_contra! win
  exact (s.witness un (show Request v B c x k u from ⟨a.req.1,win⟩)).avoids rs ri walk

theorem arm (s : Deck v C h ρ B c d) : x ∈ C := by
  obtain ⟨y,xy,hk⟩ := named_pair a.dst a.req.1
  exact (s.pair_info a.dst.1 hk xy).1

theorem h_pad (s : Deck v C h ρ B c d) :
    value v t (B t) < value v t {h,c} := by
  have win := a.req.2
  rw [v_two v t (s.apart a.req.1)] at win
  rw [v_two v t s.ch.symm]
  exact win.trans_le (add_le_add (a.high.2 _ (a.arm s)) le_rfl)

theorem h_arm (s : Deck v C h ρ B c d) :
    value v t (B t) < value v t {x,h} := by
  have win := a.req.2
  rw [v_two v t (s.apart a.req.1)] at win
  rw [v_two v t (show x ≠ h from fun e => s.away a.dst.1 (e ▸ a.req.1))]
  exact win.trans_le (add_le_add le_rfl (a.high.2 _ s.pc))

theorem paired_distinct {b : I} (sb : PairSource v ρ B b) : t ≠ b := by
  rintro rfl
  obtain ⟨q,_,eq⟩ := a.bare
  have h2 := sb.2.2
  rw [eq,card_singleton] at h2
  contradiction

theorem beats_pad (s : CycleFrame v C h ρ B c d p i k j) : v t d < v t x := by
  have win := (s.opt.pads s.deck s.nn s.no _ a.tn).trans_lt a.req.2
  rw [v_two v t s.deck.cd,v_two v t (s.deck.apart a.req.1),add_comm (v t c)] at win
  exact lt_of_add_lt_add_right win

theorem beats_foreign (s : CycleFrame v C h ρ B c d p i k j)
    (rs : PairSource v ρ B r) (rk : r ≠ k) (yr : y ∈ B r) : v t y < v t x := by
  by_contra! le
  have req : Request v B c y r t := by
    refine ⟨yr,?_⟩
    have win := a.req.2
    rw [v_two v t (s.deck.apart a.req.1)] at win
    rw [v_two v t (s.deck.apart yr)]
    exact win.trans_le (add_le_add le le_rfl)
  rcases s.roots rs with rfl|rfl|rfl
  · exact (s.rotate.rotate.witness a.tn req).avoids s.first s.ij a.path
  · exact rk rfl
  · exact (s.rotate.witness a.tn req).avoids s.first s.ik a.path

end PhysicalOffer

end EFXNPlusFive.Homogeneous.ProtectedStop
