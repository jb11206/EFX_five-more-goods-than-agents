import EFXNPlusFive.HighCycleBank

/-! The four physical residual triples when the middle slot is broad.
Only the two actual opposite-colour offers selected on the adjacent
slots are used. Both of those may have additional strict buyers. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet
set_option linter.unusedSectionVars false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t a w : I} {B : I → Finset G}
  {h c d u b x y f z g l m q : G} {T R P Q Y : Finset G} {p : I → ℕ}

open Single

/-- Opposite actual offers and one broad middle slot. -/
structure BroadFrame (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I) (B : I → Finset G)
    (c d : G) (p : I → ℕ) (i k j : I) (u b x y f z : G) : Prop
    extends CycleFrame v C h ρ B c d p i k j where
  Xi : B i = {u,b}
  Xk : B k = {x,y}
  Xj : B j = {f,z}
  highI : Top v C i h
  highK : Top v C k h
  highJ : Top v C j h
  gen : ∀ r, Function.Injective (value v r)
  bk : ¬Sole v ρ B c d k
  U : ∃ t, PhysicalOffer v C h ρ B d j i u t
  V : ∃ t, PhysicalOffer v C h ρ B c k j f t

namespace BroadFrame
variable (s : BroadFrame v C h ρ B c d p i k j u b x y f z)
include s

theorem swap : BroadFrame v C h ρ B c d p i k j u b y x f z :=
  ⟨s.toCycleFrame,s.Xi,s.Xk.trans (pair_comm x y),s.Xj,s.highI,s.highK,s.highJ,s.gen,
    s.bk,s.U,s.V⟩

theorem clear : Clear (Edge v ρ B) := s.opt.clear s.deck
theorem srcI : PairSource v ρ B i := (s.tri false).1.1
theorem srcK : PairSource v ρ B k := (s.tri false).2.1.1
theorem srcJ : PairSource v ρ B j := (s.tri false).2.2.1
theorem inr : i ≠ ρ := s.srcI.1
theorem knr : k ≠ ρ := s.srcK.1
theorem jnr : j ≠ ρ := s.srcJ.1
theorem ub : u ≠ b := pair_ne s.srcI.2.2 s.Xi
theorem xy : x ≠ y := pair_ne s.srcK.2.2 s.Xk
theorem fz : f ≠ z := pair_ne s.srcJ.2.2 s.Xj
theorem ui : u ∈ B i := by simp [s.Xi]
theorem uC : u ∈ C := by
  have := s.deck.pair_info s.inr s.Xi s.ub
  exact this.1
theorem uc : u ≠ c := s.deck.apart s.ui
theorem ud : u ≠ d := s.deck.flip.apart s.ui
theorem uh : u ≠ h := fun he => s.deck.away s.inr (he ▸ s.ui)
theorem bi : b ∈ B i := by simp [s.Xi]
theorem bC : b ∈ C := by
  have := s.deck.pair_info s.inr s.Xi s.ub
  exact this.2.1
theorem bc : b ≠ c := s.deck.apart s.bi
theorem bd : b ≠ d := s.deck.flip.apart s.bi
theorem bh : b ≠ h := fun he => s.deck.away s.inr (he ▸ s.bi)
theorem xk : x ∈ B k := by simp [s.Xk]
theorem xC : x ∈ C := by
  have := s.deck.pair_info s.knr s.Xk s.xy
  exact this.1
theorem xc : x ≠ c := s.deck.apart s.xk
theorem xd : x ≠ d := s.deck.flip.apart s.xk
theorem xh : x ≠ h := fun he => s.deck.away s.knr (he ▸ s.xk)
theorem yk : y ∈ B k := by simp [s.Xk]
theorem yC : y ∈ C := by
  have := s.deck.pair_info s.knr s.Xk s.xy
  exact this.2.1
theorem yc : y ≠ c := s.deck.apart s.yk
theorem yd : y ≠ d := s.deck.flip.apart s.yk
theorem yh : y ≠ h := fun he => s.deck.away s.knr (he ▸ s.yk)
theorem fj : f ∈ B j := by simp [s.Xj]
theorem fC : f ∈ C := by
  have := s.deck.pair_info s.jnr s.Xj s.fz
  exact this.1
theorem fc : f ≠ c := s.deck.apart s.fj
theorem fd : f ≠ d := s.deck.flip.apart s.fj
theorem fh : f ≠ h := fun he => s.deck.away s.jnr (he ▸ s.fj)
theorem zj : z ∈ B j := by simp [s.Xj]
theorem zC : z ∈ C := by
  have := s.deck.pair_info s.jnr s.Xj s.fz
  exact this.2.1
theorem zc : z ≠ c := s.deck.apart s.zj
theorem zd : z ≠ d := s.deck.flip.apart s.zj
theorem zh : z ≠ h := fun he => s.deck.away s.jnr (he ▸ s.zj)
theorem ux : u ≠ x := s.deck.no_cross s.ik s.ui s.xk
theorem uy : u ≠ y := s.deck.no_cross s.ik s.ui s.yk
theorem bx : b ≠ x := s.deck.no_cross s.ik s.bi s.xk
theorem by' : b ≠ y := s.deck.no_cross s.ik s.bi s.yk
theorem uf : u ≠ f := s.deck.no_cross s.ij s.ui s.fj
theorem uz : u ≠ z := s.deck.no_cross s.ij s.ui s.zj
theorem bf : b ≠ f := s.deck.no_cross s.ij s.bi s.fj
theorem bz : b ≠ z := s.deck.no_cross s.ij s.bi s.zj
theorem xf : x ≠ f := s.deck.no_cross s.kj s.xk s.fj
theorem xz : x ≠ z := s.deck.no_cross s.kj s.xk s.zj
theorem yf : y ≠ f := s.deck.no_cross s.kj s.yk s.fj
theorem yz : y ≠ z := s.deck.no_cross s.kj s.yk s.zj


theorem frame_stock (l : G) :
    bit h l + mark (B i) l + mark (B k) l + mark (B j) l + bit c l + bit d l =
    bit h l + bit u l + bit b l + bit x l + bit y l + bit f l + bit z l + bit c l + bit d l := by
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz]
  omega

theorem ou : Offered v ρ B c d i u := by
  obtain ⟨t,a⟩ := s.U
  exact ⟨t,a.tn,Or.inr a.req⟩
theorem ov : Offered v ρ B c d j f := by
  obtain ⟨t,a⟩ := s.V
  exact ⟨t,a.tn,Or.inl a.req⟩
theorem ox : Offered v ρ B c d k x := s.broad s.bk s.xk
theorem oy : Offered v ρ B c d k y := s.broad s.bk s.yk

theorem safeXY (r : I) (rn : r ≠ ρ) : value v r {x,y} ≤ value v r (B r) := by
  rw [← s.Xk]; exact source_pays s.srcK.2.1 s.knr r rn

theorem safeB (r : I) (rn : r ≠ ρ) : value v r {x,b} ≤ value v r (B r) := by
  rw [pair_comm]
  exact s.cross_paid s.Xi s.swap.Xk s.ou s.oy _ rn

theorem safeBY (r : I) (rn : r ≠ ρ) : value v r {b,y} ≤ value v r (B r) :=
  s.cross_paid s.Xi s.Xk s.ou s.ox _ rn

theorem safeZ (r : I) (rn : r ≠ ρ) : value v r {x,z} ≤ value v r (B r) :=
  s.rotate.cross_paid s.swap.Xk s.Xj s.oy s.ov _ rn

theorem safeYZ (r : I) (rn : r ≠ ρ) : value v r {y,z} ≤ value v r (B r) :=
  s.rotate.cross_paid s.Xk s.Xj s.ox s.ov _ rn

theorem safeBZ (r : I) (rn : r ≠ ρ) : value v r {b,z} ≤ value v r (B r) := by
  rw [pair_comm]
  exact s.rotate.rotate.cross_paid s.Xj s.Xi s.ov s.ou _ rn

theorem guard : value v ρ {x,b} < v ρ h :=
  s.capped_cross s.Xi s.swap.Xk s.ou s.oy

theorem yb_cap : value v ρ {y,b} ≤ v ρ h := s.swap.guard.le

theorem bz_cap : value v ρ {b,z} ≤ v ρ h :=
  (s.rotate.rotate.capped_cross s.Xj s.Xi s.ov s.ou).le

theorem paidT : Paid v ρ B {x,y,b} := fun r rn =>
  three_heads r s.xy s.bx.symm s.by'.symm (s.safeXY r rn) (s.safeB r rn)
    (by rw [pair_comm]; exact s.safeBY _ rn)

theorem paidU : Paid v ρ B {x,y,z} := fun r rn =>
  three_heads r s.xy s.xz s.yz (s.safeXY r rn) (s.safeZ r rn) (s.safeYZ r rn)

theorem paidN : Paid v ρ B {y,b,z} := fun r rn =>
  three_heads r s.by'.symm s.yz s.bz (by rw [pair_comm]; exact s.safeBY r rn)
    (s.safeYZ _ rn) (s.safeBZ _ rn)

theorem paidS : Paid v ρ B {x,b,z} := fun r rn =>
  three_heads r s.bx.symm s.xz s.bz (s.safeB r rn) (s.safeZ r rn) (s.safeBZ _ rn)

theorem U_reserve : value v ρ {x,y,z} < v ρ h := by
  by_contra! hr
  obtain ⟨w,fw⟩ := s.V
  obtain ⟨r,ur⟩ := s.U
  have ib : value v i (B i) ≤ value v i {h,b} := by
    rw [s.Xi,v_two _ _ s.ub,v_two _ _ s.bh.symm]
    exact add_le_add (s.highI.2 _ s.uC) le_rfl
  apply s.no
  refine s.deck.fill3 s.nn s.clear s.inr s.knr s.jnr s.inr fw.tn ur.tn
    (show Walk (Edge v ρ B) i i from .refl) fw.path ur.path
    (Or.inr (fw.avoids s.srcI s.ik)) (Or.inr (ur.avoids s.srcI s.ij))
    (Or.inr (ur.avoids s.srcK s.kj)) hr ib fw.req.2.le ur.req.2.le ?_
    (s.paidU.reserve s.nn)
    (s.deck.safe_pair hr s.deck.peak.1 s.bC s.bh.symm)
    (s.deck.safe_pair hr s.fC s.deck.pc s.fc)
    (s.deck.safe_pair hr s.uC s.deck.pd s.ud)
  intro l
  rw [s.frame_stock,mark_three s.xy s.xz s.yz,mark_two s.bh.symm,mark_two s.fc,mark_two s.ud]
  omega


theorem xy_cap : value v ρ {x,y} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.U_reserve.le

theorem xz_cap : value v ρ {x,z} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.U_reserve.le
theorem yz_cap : value v ρ {y,z} ≤ v ρ h := s.swap.xz_cap

theorem debtT : Debt v C ρ B h x y b z z {x,y,b} := by
  refine ⟨s.zC,s.zh,?_,s.paidT,
    three_heads ρ s.xy s.bx.symm s.by'.symm s.xy_cap s.guard.le s.yb_cap⟩
  intro g
  rw [mark_three s.xy s.bx.symm s.by'.symm]

theorem debtU : Debt v C ρ B h x y b z b {x,y,z} := by
  refine ⟨s.bC,s.bh,?_,s.paidU,fun _ _ =>
    (v_mono _ s.nn ρ (erase_subset _ _)).trans s.U_reserve.le⟩
  intro g
  rw [mark_three s.xy s.xz s.yz]
  omega

theorem debtS : Debt v C ρ B h x y b z y {x,b,z} := by
  refine ⟨s.yC,s.yh,?_,s.paidS,
    three_heads ρ s.bx.symm s.xz s.bz s.guard.le s.xz_cap s.bz_cap⟩
  intro g
  rw [mark_three s.bx.symm s.xz s.bz]
  omega

theorem debtN : Debt v C ρ B h x y b z x {y,b,z} := by
  refine ⟨s.xC,s.xh,?_,s.paidN,
    three_heads ρ s.by'.symm s.yz s.bz s.yb_cap s.yz_cap s.bz_cap⟩
  intro g
  rw [mark_three s.by'.symm s.yz s.bz]
  omega

end BroadFrame
end EFXNPlusFive.Homogeneous.ProtectedStop
