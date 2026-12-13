import EFXNPlusFive.SingleTriad
import EFXNPlusFive.ExchangeMarket
import EFXNPlusFive.HighStationary

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous.Single
open Finset Quartet ProtectedStop Exchange
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}

variable {D L : Finset I} {F H : I → ℝ}
  {U V A : I → Finset G} {S Z : Finset G} {σ : Equiv.Perm I}
  {α β : ℝ}

theorem up_price (op : Contest v ρ i k j B c d u b x y f z U) :
    ∀ a ∈ rows ρ i, old v B a ≤ old v U a := op.paid

theorem shown_high (table : AtTable ρ i k j B U P Q) (v : I → G → ℝ) :
    Sold v (rows ρ i) (old v U) (pairBook B k j P Q) :=
  table.sold (fun _ _ => le_rfl)

theorem basic (op : Contest v ρ i k j B c d u b x y f z U)
    (pay : SeatsPay v ρ B T) : Tested v ρ i U T :=
  fun a ad => (pay _ (mem_rows.mp ad).1).trans (op.paid a ad)


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem covP : Covered v ρ B h i {u,d} := s.pair_covered s.uC s.deck.pd s.ud
theorem covK : Covered v ρ B h i {f,c} := s.pair_covered s.fC s.deck.pc s.fc
theorem covJ : Covered v ρ B h i {u,z} := s.pair_covered s.uC s.zC s.uz
theorem covL : Covered v ρ B h i {f,b} := s.pair_covered s.fC s.bC s.bf.symm
theorem covN : Covered v ρ B h i {f,y} := s.pair_covered s.fC s.yC s.yf.symm
theorem covB : Covered v ρ B h i {u,y} := s.pair_covered s.uC s.yC s.uy
theorem covXj : Covered v ρ B h i {f,z} := s.pair_covered s.fC s.zC s.fz

theorem fullXj : SeatsPay v ρ B {f,z} := by
  intro a an
  rw [← s.Xj]; exact source_pays s.srcJ.2.1 s.jnr a an

theorem drop_RP (dt : Debt v C ρ B h x y b z l R)
    (sale : Sold v (rows ρ i) F (pairBook B k j R {u,d}))
    (tri : Triad v ρ i k j B h c d F R {u,d} T)
    (kit : ({f,c} : Finset G) ⊆ T) : False := by
  by_cases pay : v i u ≤ max (value v i R) (value v i T)
  · exact s.two_choices tri sale (s.K_insert kit) dt.paid s.covP.1
      (Face.two s.ud pay (s.flip.i_u.trans pay))
  have un := lt_of_not_ge pay
  have le := un.le.trans (in_packet s.nn i (show u ∈ ({u,d} : Finset G) by simp))
  have fj := in_packet s.nn j (kit (show f ∈ ({f,c} : Finset G) by simp))
  exact s.j_choice tri.swap (flip_pair s.kd s.jd s.kj sale) (s.K_extend kit)
    s.covP.1 dt.paid (s.j_P.mono (fj.trans (le_max_right _ _)))
    (Face.of_full s.nn ((max_le_iff.mp le).2)) (Face.of_full s.nn ((max_le_iff.mp le).1))

theorem drop_RK (dt : Debt v C ρ B h x y b z l R)
    (sale : Sold v (rows ρ i) F (pairBook B k j R {f,c}))
    (tri : Triad v ρ i k j B h c d F R {f,c} T)
    (pit : ({u,d} : Finset G) ⊆ T) : False :=
  s.one_colour sale tri (s.P_insert pit) dt.paid s.covK.1
    (s.i_K.mono (in_packet s.nn i (pit (by simp))))

variable (op : Contest v ρ i k j B c d u b x y f z U)
include op

theorem TP_end (shown : AtTable ρ i k j B U {x,y,b} {u,d}) : False := by
  have sale := shown.sold op.paid
  have cap := s.reserve_check sale s.covXj (s.debt_covered s.debtT) s.covP s.deck.pc s.deck.ch (by
    intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,
      mark_two s.ud,mark_three s.xy s.bx.symm s.by'.symm]
    omega)
  have guard : Guard v ρ i h (old v U) {f,z,c} :=
    Guard.triple s.fz s.fc s.zc cap s.K_cap.le s.z_cap
      (basic op s.fullXj) (s.TP_test op shown) (basic op s.pay_z)
  refine s.drop_RP s.debtT (shown_high shown v)
    (s.triad (up_price op) ?_ (s.debt_covered s.debtT) s.covP guard) (pair_subset (by simp) (by simp))
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,
    mark_three s.fz s.fc s.zc,mark_three s.xy s.bx.symm s.by'.symm]
  omega

theorem UP_end (shown : AtTable ρ i k j B U {x,y,z} {u,d}) : False := by
  have sale := shown.sold op.paid
  have cap := s.reserve_check sale s.covL (s.debt_covered s.debtU) s.covP s.deck.pc s.deck.ch (by
    intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,
      mark_two s.bf.symm,mark_two s.ud,mark_three s.xy s.xz s.yz]
    omega)
  have guard : Guard v ρ i h (old v U) {f,b,c} :=
    Guard.triple s.bf.symm s.fc s.bc cap s.K_cap.le s.b_cap
      ((s.UP_test op shown).2) ((s.UP_test op shown).1) (basic op s.pay_b)
  refine s.drop_RP s.debtU (shown_high shown v)
    (s.triad (up_price op) ?_ (s.debt_covered s.debtU) s.covP guard) (pair_subset (by simp) (by simp))
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,
    mark_three s.bf.symm s.fc s.bc,mark_three s.xy s.xz s.yz]
  omega

theorem SP_end (ok : Permit v ρ i k B c d u b x y f z)
    (shown : AtTable ρ i k j B U {x,b,z} {u,d}) : False := by
  have sale := shown.sold op.paid
  have cap := s.reserve_check sale s.covN (s.debt_covered s.debtS) s.covP s.deck.pc s.deck.ch (by
    intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,
      mark_two s.yf.symm,mark_two s.ud,mark_three s.bx.symm s.xz s.bz]
    omega)
  have guard : Guard v ρ i h (old v U) {f,y,c} :=
    Guard.triple s.yf.symm s.fc s.yc cap s.K_cap.le (s.y_cap ok.1.bid ok.2.1)
      (s.SP_N op ok shown) (s.SP_test op shown) (basic op (s.pay_y ok.1.bid))
  refine s.drop_RP s.debtS (shown_high shown v)
    (s.triad (up_price op) ?_ (s.debt_covered s.debtS) s.covP guard) (pair_subset (by simp) (by simp))
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,
    mark_three s.yf.symm s.fc s.yc,mark_three s.bx.symm s.xz s.bz]
  omega

theorem TK_end (shown : AtTable ρ i k j B U {x,y,b} {f,c}) : False := by
  have sale := shown.sold op.paid
  have cap := s.reserve_check sale s.covJ (s.debt_covered s.debtT) s.covK s.deck.pd s.deck.flip.ch (by
    intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,
      mark_two s.uz,mark_two s.fc,mark_three s.xy s.bx.symm s.by'.symm]
    omega)
  have guard : Guard v ρ i h (old v U) {u,z,d} :=
    Guard.triple s.uz s.ud s.zd cap s.P_cap.le s.flip.z_cap
      ((s.TK_test op shown).2) ((s.TK_test op shown).1) (basic op s.flip.pay_z)
  refine s.drop_RK s.debtT (shown_high shown v)
    (s.triad (up_price op) ?_ (s.debt_covered s.debtT) s.covK guard) (pair_subset (by simp) (by simp))
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.fc,
    mark_three s.uz s.ud s.zd,mark_three s.xy s.bx.symm s.by'.symm]
  omega

theorem SK_end (shown : AtTable ρ i k j B U {x,b,z} {f,c}) : False := by
  have sale := shown.sold op.paid
  have cap := s.reserve_check sale s.covB (s.debt_covered s.debtS) s.covK s.deck.pd s.deck.flip.ch (by
    intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,
      mark_two s.uy,mark_two s.fc,mark_three s.bx.symm s.xz s.bz]
    omega)
  have guard : Guard v ρ i h (old v U) {u,y,d} :=
    Guard.triple s.uy s.ud s.yd cap s.P_cap.le (s.flip.y_cap (s.via_S sale).bid (s.not_b sale))
      (basic op (not_bid (s.not_b sale))) (s.SK_test op shown) (basic op (s.flip.pay_y (s.via_S sale).bid))
  refine s.drop_RK s.debtS (shown_high shown v)
    (s.triad (up_price op) ?_ (s.debt_covered s.debtS) s.covK guard) (pair_subset (by simp) (by simp))
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.fc,
    mark_three s.uy s.ud s.yd,mark_three s.bx.symm s.xz s.bz]
  omega

theorem UL_end (shown : AtTable ρ i k j B U {x,y,z} {f,b}) : False := by
  have guard : Guard v ρ i h (old v U) {u,c,d} :=
    Guard.triple s.uc s.ud s.deck.cd s.flip.P_cap.le s.P_cap.le s.pad_cap
      (s.flip.UL_test (opposite op) shown) (s.UL_test op shown) (basic op s.pay_pad)
  have back := s.pair_play s.U_via s.viaP (Or.inl (s.onlyU.ban s.srcJ s.kj.symm))
  have low := s.switched (flip_pair s.kd s.jd s.kj back)
    (show ({u,d} : Finset G) ⊆ {u,c,d} from pair_subset (by simp) (by simp))
  refine s.one_colour (flip_pair s.kd s.jd s.kj (shown_high shown v))
    (s.triad (up_price op) ?_ s.covL (s.debt_covered s.debtU) guard)
    low s.covL.1 s.paidU (s.i_U.mono (in_packet s.nn i (by simp)))
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.bf.symm,
    mark_three s.uc s.ud s.deck.cd,mark_three s.xy s.xz s.yz]
  omega

end Arena
end
#print axioms Arena.TP_end
#print axioms Arena.TK_end
#print axioms Arena.UP_end
#print axioms Arena.UL_end
#print axioms Arena.SP_end
#print axioms Arena.SK_end
end EFXNPlusFive.Homogeneous.Single
