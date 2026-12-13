import EFXNPlusFive.SingleBoard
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

theorem Covered.stage (cv : Covered v ρ B h i T) (hr : v ρ h ≤ value v ρ R)
    (hi : v i h ≤ value v i Y) (hf : ∀ a ∈ rows ρ i, old v B a ≤ F a) :
    Stage v ρ i R Y F T :=
  ⟨fun _ gt => (cv.2.1 _ gt).trans hr,fun _ gt => (cv.2.2 _ gt).trans hi,
    fun a ad _ gt => (cv.1 _ (mem_rows.mp ad).1 _ gt).trans (hf a ad)⟩

theorem v_tri (v : I → G → ℝ) (i : I) (lm : l ≠ m) (lq : l ≠ q) (mq : m ≠ q) :
    value v i {l,m,q} = v i l + v i m + v i q := by
  simp [value,lm,lq,mq,add_assoc]

theorem off_path (via : ¬Via v ρ B r T) (rn : r ≠ ρ) :
    value v r T ≤ value v r (B r) :=
  le_of_not_gt fun gt => via ⟨r,⟨rn,gt⟩,.refl⟩


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem i_f : v i f ≤ v i u := by
  have ht := off_path (s.onlyL.ban s.srcI s.ij) s.inr
  rw [s.Xi,v_two _ _ s.bf.symm,v_two _ _ s.ub] at ht
  exact le_of_add_le_add_right ht

theorem i_z : v i z ≤ v i u := by
  have ht := s.safeBZ i s.inr
  rw [pair_comm,s.Xi,v_two _ _ s.bz.symm,v_two _ _ s.ub] at ht
  exact le_of_add_le_add_right ht

theorem j_u : v j u ≤ v j f := by
  have ht := off_path s.noJ s.jnr
  rw [s.Xj,v_two _ _ s.uz,v_two _ _ s.fz] at ht
  exact le_of_add_le_add_right ht

theorem j_y : v j y ≤ v j f := by
  have ht := s.safeYZ j s.jnr
  rw [s.Xj,v_two _ _ s.yz,v_two _ _ s.fz] at ht
  exact le_of_add_le_add_right ht

theorem i_u : v i c ≤ v i u := s.opt.arm_pad s.deck s.inr (s.Xi.trans (pair_comm _ _)) s.ub.symm
theorem i_b : v i c ≤ v i b := s.opt.arm_pad s.deck s.inr s.Xi s.ub
theorem j_f : v j c ≤ v j f := s.opt.arm_pad s.deck s.jnr (s.Xj.trans (pair_comm _ _)) s.fz.symm
theorem j_z : v j c ≤ v j z := s.opt.arm_pad s.deck s.jnr s.Xj s.fz

theorem i_U : Face v i (v i u) {x,y,z} := by
  have le {l : G} {T : Finset G} (dt : Debt v C ρ B h x y b z l T) :
      value v i T ≤ v i u + v i b := by
    rw [← v_two _ _ s.ub,← s.Xi]
    exact (s.low_debt dt).le.trans (s.deck.paid _ _ s.highI.1)
  apply Face.three s.xy s.xz s.yz
  · have ht := le s.debtT
    rw [v_tri _ _ s.xy s.bx.symm s.by'.symm] at ht
    rw [v_two _ _ s.xy]
    exact le_of_add_le_add_right ht
  · have ht := le s.debtS
    rw [v_tri _ _ s.bx.symm s.xz s.bz,add_right_comm] at ht
    rw [v_two _ _ s.xz]
    exact le_of_add_le_add_right ht
  · have ht := le s.debtN
    rw [v_tri _ _ s.by'.symm s.yz s.bz,add_right_comm] at ht
    rw [v_two _ _ s.yz]
    exact le_of_add_le_add_right ht

theorem pay_pad : SeatsPay v ρ B {c,d} := s.opt.pads s.deck s.nn s.no

theorem pay_b : SeatsPay v ρ B {b,c} := fun r rn =>
  le_of_not_gt fun gt => s.ub.symm (s.soleI r b rn (Or.inl ⟨s.bi,gt⟩))

theorem pay_z : SeatsPay v ρ B {z,c} := fun r rn =>
  le_of_not_gt fun gt => s.fz.symm (s.soleJ r z rn (Or.inl ⟨s.zj,gt⟩))

theorem pay_y (bid : Bid v ρ B {x,b,z}) : SeatsPay v ρ B {y,c} := by
  rcases s.wide with cheap|sole
  · obtain ⟨t,tn,gt⟩ := bid
    exact False.elim (gt.not_ge (cheap _ tn))
  exact fun r rn => le_of_not_gt fun gt => s.xy.symm (sole r y rn (Or.inl ⟨s.yk,gt⟩))

theorem nonoffer_cap (an : a ≠ ρ) (ap : B a = {l,m}) (lm : l ≠ m) (high : Top v C a h)
    (hc : SeatsPay v ρ B {m,c}) (hd : SeatsPay v ρ B {m,d}) :
    value v ρ {m,c,d} < v ρ h := by
  obtain ⟨lC,_,lh,_,_,mc,_,md⟩ := s.deck.pair_info an ap lm
  have paid : Paid v ρ B {m,c,d} := fun r rn =>
    three_heads r mc md s.deck.cd (hc r rn) (hd r rn) (s.pay_pad r rn)
  by_contra! win
  have keep : value v a (B a) ≤ value v a {l,h} := by
    rw [ap,v_two _ _ lm,v_two _ _ lh]
    exact add_le_add le_rfl (high.2 _ (s.deck.pair_info an ap lm).2.1)
  apply s.no
  refine s.deck.fill1 s.nn s.clear an an (.refl) win keep ?_
    (paid.reserve s.nn) (s.deck.safe_pair win lC s.deck.peak.1 lh)
  intro g
  rw [ap,mark_three mc md s.deck.cd,mark_two lh,mark_two lm]
  omega

theorem b_pad : value v ρ {b,c,d} < v ρ h :=
  s.nonoffer_cap s.inr s.Xi s.ub s.highI s.pay_b s.flip.pay_b

theorem z_pad : value v ρ {z,c,d} < v ρ h :=
  s.nonoffer_cap s.jnr s.Xj s.fz s.highJ s.pay_z s.flip.pay_z

theorem y_pad (bid : Bid v ρ B {x,b,z}) (nb : ¬Bid v ρ B {u,y}) :
    value v ρ {y,c,d} < v ρ h :=
  s.nonoffer_cap s.knr s.Xk s.xy (s.branch.resolve_right nb) (s.pay_y bid) (s.flip.pay_y bid)

theorem b_cap : value v ρ {b,c} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.b_pad.le
theorem z_cap : value v ρ {z,c} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.z_pad.le
theorem pad_cap : value v ρ {c,d} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.b_pad.le
theorem y_cap (bid : Bid v ρ B {x,b,z}) (nb : ¬Bid v ρ B {u,y}) :
    value v ρ {y,c} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans (s.y_pad bid nb).le


theorem repriced (cv : Covered v ρ B h i T) (hr : v ρ h ≤ value v ρ R)
    (hi : v i h ≤ value v i Y) (hf : ∀ a ∈ rows ρ i, a ≠ j → old v B a ≤ F a)
    (hj : Face v j (F j) T) : Stage v ρ i R Y F T := by
  refine ⟨fun _ gt => (cv.2.1 _ gt).trans hr,fun _ gt => (cv.2.2 _ gt).trans hi,?_⟩
  intro a ad
  by_cases aj : a = j
  · exact aj.symm ▸ hj
  exact fun _ gt => (cv.1 _ (mem_rows.mp ad).1 _ gt).trans (hf a ad aj)

theorem P_cap : value v ρ {u,d} < v ρ h := by
  by_contra! win
  have hi := in_packet s.nn i (show h ∈ ({h,c} : Finset G) by simp)
  have sale : Tables v ρ i B k j {x,y,b} {f,z} := by
    apply Exchange.Sold.identity
    intro r _
    by_cases rk : r = k
    · rw [rk,pair_at_k s.kj,old,s.Xk]
      exact v_mono _ s.nn _ (pair_subset (by simp) (by simp))
    by_cases rj : r = j
    · rw [rj,pair_at_j,old,s.Xj]
    rw [pair_other rk rj]; exact le_rfl
  have weak : ∀ a ∈ rows ρ i, old v B a ≤ old v B a := fun _ _ => le_rfl
  refine s.reject2 sale ?_ ((s.pair_covered s.uC s.deck.pd s.ud).stage win hi weak)
    ((s.pair_covered s.highI.1 s.deck.pc s.deck.ch.symm).stage win hi weak)
    ((s.debt_covered s.debtT).stage win hi weak) ((s.pair_covered s.fC s.zC s.fz).stage win hi weak)
  intro g
  rw [s.frame_stock,mark_two s.ud,mark_two s.deck.ch.symm,mark_three s.xy s.bx.symm s.by'.symm,
    mark_two s.fz]
  omega

theorem K_cap : value v ρ {f,c} < v ρ h := by
  by_contra! win
  let F : I → ℝ := fun a => if a = j then v j h else old v B a
  have hj : F j = v j h := by simp [F]
  have weak : ∀ a ∈ rows ρ i, a ≠ j → old v B a ≤ F a := fun _ _ ne => by simp [F,ne]
  have lo : ∀ a ∈ rows ρ i, a ≠ j → F a ≤ old v B a := fun _ _ ne => by simp [F,ne]
  have keep : F j ≤ value v j {h,d} := hj.le.trans (in_packet s.nn _ (by simp))
  have sale := s.one_play s.U_via lo keep
  have hi : v i h ≤ value v i {u,b} := by rw [← s.Xi]; exact s.deck.paid i _ s.highI.1
  have cv {l m : G} (lC : l ∈ C) (mC : m ∈ C) (lm : l ≠ m) :
      Stage v ρ i {f,c} {u,b} F {l,m} :=
    s.repriced (s.pair_covered lC mC lm) win hi weak (by
      rw [hj]; exact Face.two lm (s.highJ.2 _ lC) (s.highJ.2 _ mC))
  have pj : Face v j (F j) {x,y,z} := by
    rw [hj]
    exact Face.of_full s.nn (s.j_U .refl).le
  refine s.reject2 sale ?_ (cv s.fC s.deck.pc s.fc) (cv s.uC s.bC s.ub)
    (s.repriced (s.debt_covered s.debtU) win hi weak pj)
    (cv s.highI.1 s.deck.pd s.deck.flip.ch.symm)
  intro g
  rw [s.frame_stock,mark_two s.fc,mark_two s.ub,mark_three s.xy s.xz s.yz,
    mark_two s.deck.flip.ch.symm]
  omega

end Arena
end
#print axioms Arena.P_cap
#print axioms Arena.K_cap
#print axioms Arena.y_cap
#print axioms Arena.i_U
end EFXNPlusFive.Homogeneous.Single
