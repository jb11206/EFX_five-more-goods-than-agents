import EFXNPlusFive.SingleInitial

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous.Single
open Finset Quartet ProtectedStop
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}

/-- A tested three-label debt and the physical label left over when
using the two complementary mixed arms. -/
structure Debt (v : I → G → ℝ) (C : Finset G) (ρ : I) (B : I → Finset G)
    (h x y b z l : G) (T : Finset G) : Prop where
  active : l ∈ C
  away : l ≠ h
  stock : ∀ g, mark T g + bit l g = bit x g + bit y g + bit b g + bit z g
  paid : Paid v ρ B T
  cap : ∀ g ∈ T, value v ρ (T.erase g) ≤ v ρ h

namespace Frame
variable (s : Frame v C ρ B h c d p i k j u b x y f z)
include s

theorem xy_cap : value v ρ {x,y} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.U_reserve.le

theorem xz_cap : value v ρ {x,z} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.U_reserve.le

theorem yb_cap : value v ρ {y,b} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.N_reserve.le

theorem bz_cap : value v ρ {b,z} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.N_reserve.le

theorem debtT (guard : value v ρ {x,b} ≤ v ρ h) : Debt v C ρ B h x y b z z {x,y,b} := by
  refine ⟨s.zC,s.zh,?_,s.paidT,
    three_heads ρ s.xy s.bx.symm s.by'.symm s.xy_cap guard s.yb_cap⟩
  intro g
  rw [mark_three s.xy s.bx.symm s.by'.symm]

theorem debtU : Debt v C ρ B h x y b z b {x,y,z} := by
  refine ⟨s.bC,s.bh,?_,s.paidU,fun _ _ =>
    (v_mono _ s.nn ρ (erase_subset _ _)).trans s.U_reserve.le⟩
  intro g
  rw [mark_three s.xy s.xz s.yz]
  omega

theorem debtS (guard : value v ρ {x,b} ≤ v ρ h) : Debt v C ρ B h x y b z y {x,b,z} := by
  refine ⟨s.yC,s.yh,?_,s.paidS,
    three_heads ρ s.bx.symm s.xz s.bz guard s.xz_cap s.bz_cap⟩
  intro g
  rw [mark_three s.bx.symm s.xz s.bz]
  omega

theorem debtN : Debt v C ρ B h x y b z x {y,b,z} := by
  refine ⟨s.xC,s.xh,?_,s.paidN,fun _ _ =>
    (v_mono _ s.nn ρ (erase_subset _ _)).trans s.N_reserve.le⟩
  intro g
  rw [mark_three s.by'.symm s.yz s.bz]
  omega

theorem cone (dt : Debt v C ρ B h x y b z l T) (path : Walk (Edge v ρ B) i t) :
    value v t T < v t h :=
  s.trial_i path dt.active dt.away dt.stock dt.paid dt.cap

theorem low_debt (dt : Debt v C ρ B h x y b z l T) : value v i T < v i h :=
  s.cone dt .refl

theorem reserve (dt : Debt v C ρ B h x y b z l T) : value v ρ T < v ρ h := by
  by_contra! hr
  obtain ⟨w,fw⟩ := s.V
  obtain ⟨r,ur⟩ := s.flip.U
  have pay := pay_top s.nn s.highI (show h ∈ ({h,l} : Finset G) by simp)
  apply s.no
  refine three_test s.deck s.nn s.clear s.inr s.knr s.jnr
    (show Walk (Edge v ρ B) i i from .refl) fw.path ur.path
    (Or.inr (fw.exclude s.srcI s.ik)) (Or.inr (ur.exclude s.srcI s.ij))
    (Or.inr (ur.exclude s.srcK s.kj)) hr pay fw.gain.le ur.gain.le ?_
    (dt.paid.reserve s.nn) (s.deck.safe_pair hr s.deck.peak.1 dt.active dt.away.symm) ?_
    (pair_pkt s.fC s.deck.pc s.fc) (pair_pkt s.uC s.deck.pd s.ud)
  · intro g
    rw [s.frame_stock,mark_two dt.away.symm,mark_two s.fc,mark_two s.ud]
    have := dt.stock g
    omega
  · exact fun g _ => (v_mono v s.nn i (erase_subset g T)).trans
      ((s.low_debt dt).le.trans (pay _ s.highI.1))

theorem test_j (dt : Debt v C ρ B h x y b z l T)
    (jt : Walk (Edge v ρ B) j t)
    (it' : Walk (Edge v ρ B) i a)
    (nja : ¬Walk (Edge v ρ B) j a)
    (gain : value v a (B a) ≤ value v a P) (pk : Packet C P)
    (qc : q ∈ C) (qh : q ≠ h)
    (bal : ∀ g, mark T g + bit q g + bit f g + bit c g + mark P g =
      mark (B j) g + mark (B k) g + mark (B i) g + bit c g + bit d g) :
    value v t T < v t h := by
  by_contra! haveT
  have high := high_cone s.deck s.opt s.pr s.nn s.no s.hc s.tri.rotate.rotate
    s.ij.symm s.kj.symm s.ik s.highJ (walk_away jt s.jnr) jt
  have pay : ∀ m ∈ C, v t m ≤ value v t T := fun _ mc => (high.2 _ mc).trans haveT
  have hr := in_packet s.nn ρ (show h ∈ ({h,q} : Finset G) by simp)
  obtain ⟨w,fw⟩ := s.V
  apply s.no
  refine three_test s.deck s.nn s.clear s.jnr s.knr s.inr jt fw.path it'
    (Or.inr (fw.exclude s.srcJ s.kj.symm)) (Or.inr nja)
    (Or.inl (fw.exclude s.srcI s.ik))
    hr pay fw.gain.le gain ?_ (s.deck.safe_pair hr s.deck.peak.1 qc qh.symm)
    (fun r g gt => lift_cost ((dt.cap g gt).trans hr) (fun m mn => dt.paid m mn g gt) r)
    ?_ (pair_pkt s.fC s.deck.pc s.fc) pk
  · intro g
    rw [mark_two qh.symm,mark_two s.fc]
    have := bal g
    omega
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · simpa [qh.symm,v_one] using pay _ qc
    · simpa [erase_insert_of_ne qh.symm,v_one] using haveT

theorem j_U (jt : Walk (Edge v ρ B) j t) : value v t {x,y,z} < v t h := by
  refine s.test_j s.debtU jt (show Walk (Edge v ρ B) i i from .refl)
    (fun ji => s.ij.symm (source_only s.srcI.2.1 ji)) (show value v i (B i) ≤ value v i (B i) from le_rfl)
    (s.deck.form _ s.inr) s.deck.pd s.deck.flip.ch ?_
  intro g
  rw [s.Xj,s.Xk,mark_three s.xy s.xz s.yz,mark_two s.fz,mark_two s.xy]
  omega

theorem j_N (jt : Walk (Edge v ρ B) j t) : value v t {y,b,z} < v t h := by
  obtain ⟨a,ax⟩ := s.flip.X
  refine s.test_j s.debtN jt ax.path
    (ax.exclude s.srcJ s.ij.symm) ax.gain.le
    (pair_pkt s.xC s.deck.pd s.xd) s.uC s.uh ?_
  intro g
  rw [s.Xj,s.Xk,s.Xi,mark_three s.by'.symm s.yz s.bz,mark_two s.fz,
    mark_two s.xy,mark_two s.ub,mark_two s.xd]
  omega

theorem k_N (kt : Walk (Edge v ρ B) k t) :
    ∃ g ∈ C, value v t {y,b,z} < v t g := by
  by_contra! pay
  obtain ⟨w,xw⟩ := s.X
  obtain ⟨r,ur⟩ := s.flip.U
  have hr := in_packet s.nn ρ (show h ∈ ({h,f} : Finset G) by simp)
  apply s.no
  refine three_test s.deck s.nn s.clear s.knr s.inr s.jnr kt xw.path ur.path
    (Or.inr (xw.exclude s.srcK s.ik.symm)) (Or.inr (ur.exclude s.srcK s.kj))
    (Or.inr (ur.exclude s.srcI s.ij))
    hr pay xw.gain.le ur.gain.le ?_ (s.deck.safe_pair hr s.deck.peak.1 s.fC s.fh.symm)
    (fun i g gt => lift_cost ((s.debtN.cap g gt).trans hr) (fun m mn => s.paidN m mn g gt) i)
    ?_ (pair_pkt s.xC s.deck.pc s.xc) (pair_pkt s.uC s.deck.pd s.ud)
  · intro g
    rw [s.Xi,s.Xk,s.Xj,mark_three s.by'.symm s.yz s.bz,mark_two s.fh.symm,mark_two s.xc,
      mark_two s.ud,mark_two s.ub,mark_two s.xy,mark_two s.fz]
    omega
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · simpa [s.fh.symm,v_one] using pay _ s.fC
    · simpa [erase_insert_of_ne s.fh.symm,v_one] using pay _ s.deck.peak.1

end Frame
end
#print axioms Frame.cone
#print axioms Frame.reserve
#print axioms Frame.j_U
#print axioms Frame.j_N
#print axioms Frame.k_N
end EFXNPlusFive.Homogeneous.Single
