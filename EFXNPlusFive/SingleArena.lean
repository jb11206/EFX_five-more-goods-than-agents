import EFXNPlusFive.SingleDebt

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous.Single
open Finset Quartet ProtectedStop
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}
/-- The common two-single and three-single market. The target k need
not have one offered arm; if it has two, the S debt is already paid. -/
structure Arena (v : I → G → ℝ) (C : Finset G) (ρ : I) (B : I → Finset G)
    (h c d : G) (p : I → ℕ) (i k j : I) (u b x y f z : G) : Prop where
  deck : Deck v C h ρ B c d
  opt : Optimal v C h ρ B p
  pr : Priority v C h p
  nn : ∀ i g, 0 ≤ v i g
  no : ¬∃ A : OwnerMap I G, IsEFX v A
  hc : C.card = 9
  gen : ∀ i, Function.Injective (value v i)
  tri : Cycle v ρ B c d i k j
  ik : i ≠ k
  ij : i ≠ j
  kj : k ≠ j
  Xi : B i = {u,b}
  Xk : B k = {x,y}
  Xj : B j = {f,z}
  highI : Top v C i h
  highJ : Top v C j h
  topK : Top v C k h ∨ Top v C k x
  soleI : ∀ t g, t ≠ ρ → (Request v B c g i t ∨ Request v B d g i t) → g = u
  soleJ : ∀ t g, t ≠ ρ → (Request v B c g j t ∨ Request v B d g j t) → g = f
  safeB : ∀ i, i ≠ ρ → value v i {x,b} ≤ value v i (B i)
  safeZ : ∀ i, i ≠ ρ → value v i {x,z} ≤ value v i (B i)
  safeBY : ∀ r, r ≠ ρ → value v r {b,y} ≤ value v r (B r)
  safeBZ : ∀ r, r ≠ ρ → value v r {b,z} ≤ value v r (B r)
  safeYZ : ∀ r, r ≠ ρ → value v r {y,z} ≤ value v r (B r)
  guard : value v ρ {x,b} ≤ v ρ h
  U_reserve : value v ρ {x,y,z} < v ρ h
  N_reserve : value v ρ {y,b,z} < v ρ h
  j_N : ∀ t, Walk (Edge v ρ B) j t → value v t {y,b,z} ≤ value v t (B t)
  k_N : ∀ t, Walk (Edge v ρ B) k t → value v t {y,b,z} ≤ value v t (B t)
  wide : (∀ r, r ≠ ρ → value v r {x,b,z} ≤ value v r (B r)) ∨
    (∀ t g, t ≠ ρ → (Request v B c g k t ∨ Request v B d g k t) → g = x)
  branch : Top v C k h ∨ ∃ r, r ≠ ρ ∧ value v r (B r) < value v r {u,y}


theorem Frame.arena (s : Frame v C ρ B h c d p i k j u b x y f z)
    (guard : value v ρ {x,b} ≤ v ρ h)
    (branch : Top v C k h ∨ ∃ r, r ≠ ρ ∧ value v r (B r) < value v r {u,y}) :
    Arena v C ρ B h c d p i k j u b x y f z := by
  refine ⟨s.deck,s.opt,s.pr,s.nn,s.no,s.hc,s.gen,s.tri,s.ik,s.ij,s.kj,s.Xi,s.Xk,s.Xj,
    s.highI,s.highJ,s.topK,s.soleI,s.soleJ,s.safeB,s.safeZ,s.safeBY,s.safeBZ,s.safeYZ,
    guard,s.U_reserve,s.N_reserve,?_,?_,Or.inr s.soleK,branch⟩
  · exact fun t jt => (s.j_N jt).le.trans (s.deck.paid _ _ s.deck.peak.1)
  · intro t kt
    obtain ⟨g,gc,le⟩ := s.k_N kt
    exact le.le.trans (s.deck.paid _ _ gc)

namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem flip : Arena v C ρ B h d c p i k j u b x y f z := by
  refine ⟨s.deck.flip,s.opt,s.pr,s.nn,s.no,s.hc,s.gen,s.tri.flip,s.ik,s.ij,s.kj,s.Xi,s.Xk,s.Xj,
    s.highI,s.highJ,s.topK,fun _ _ tn h => s.soleI _ _ tn h.symm,
    fun _ _ tn h => s.soleJ _ _ tn h.symm,s.safeB,s.safeZ,s.safeBY,s.safeBZ,s.safeYZ,
    s.guard,s.U_reserve,s.N_reserve,s.j_N,s.k_N,?_,s.branch⟩
  exact s.wide.imp_right (fun sole _ _ tn h => sole _ _ tn h.symm)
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

theorem u_arc (tn : t ≠ ρ) (req : Request v B c u i t) :
    Arc v C ρ B h c u j i t :=
  exact_arc s.deck s.opt s.pr s.nn s.no s.hc s.tri s.ik s.ij s.kj tn req

theorem x_arc (tn : t ≠ ρ) (req : Request v B c x k t) :
    Arc v C ρ B h c x i k t :=
  exact_arc s.deck s.opt s.pr s.nn s.no s.hc s.tri.rotate s.kj s.ik.symm s.ij.symm tn req

theorem f_arc (tn : t ≠ ρ) (req : Request v B c f j t) :
    Arc v C ρ B h c f k j t :=
  exact_arc s.deck s.opt s.pr s.nn s.no s.hc s.tri.rotate.rotate s.ij.symm s.kj.symm s.ik tn req

theorem U : ∃ t, Arc v C ρ B h c u j i t := by
  obtain ⟨_,_,l,t,tn,_,req⟩ : Mixed v ρ B c j i := (s.tri false).2.2
  exact ⟨t,s.u_arc tn (s.soleI _ _ tn (Or.inl req) ▸ req)⟩
theorem X : ∃ l t, l ∈ B k ∧ Arc v C ρ B h c l i k t := by
  obtain ⟨_,_,l,t,tn,_,req⟩ : Mixed v ρ B c i k := (s.tri false).1
  exact ⟨l,t,req.1,exact_arc s.deck s.opt s.pr s.nn s.no s.hc s.tri.rotate
    s.kj s.ik.symm s.ij.symm tn req⟩
theorem V : ∃ t, Arc v C ρ B h c f k j t := by
  obtain ⟨_,_,l,t,tn,_,req⟩ : Mixed v ρ B c k j := (s.tri false).2.1
  exact ⟨t,s.f_arc tn (s.soleJ _ _ tn (Or.inl req) ▸ req)⟩


theorem frame_stock (l : G) :
    bit h l + mark (B i) l + mark (B k) l + mark (B j) l + bit c l + bit d l =
    bit h l + bit u l + bit b l + bit x l + bit y l + bit f l + bit z l + bit c l + bit d l := by
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz]
  omega

theorem safeXY (a : I) (an : a ≠ ρ) : value v a {x,y} ≤ value v a (B a) := by
  rw [← s.Xk]; exact source_pays s.srcK.2.1 s.knr a an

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


theorem trial_i (it : Walk (Edge v ρ B) i t)
    (lc : l ∈ C) (lh : l ≠ h)
    (bal : ∀ g, mark T g + bit l g = bit x g + bit y g + bit b g + bit z g)
    (paid : Paid v ρ B T) (cap : ∀ g ∈ T, value v ρ (T.erase g) ≤ v ρ h) :
    value v t T < v t h := by
  by_contra! win
  have hi := high_cone s.deck s.opt s.pr s.nn s.no s.hc s.tri s.ik s.ij s.kj s.highI
    (walk_away it s.inr) it
  obtain ⟨w,fw⟩ := s.V
  obtain ⟨r,ur⟩ := s.flip.U
  have hr := in_packet s.nn ρ (show h ∈ ({h,l} : Finset G) by simp)
  have safe : Safe v (cost v ρ B {h,l}) T := by
    intro a g gt
    exact lift_cost ((cap _ gt).trans hr) (fun j jn => paid j jn g gt) a
  have pay : ∀ g ∈ C, v t g ≤ value v t T := fun _ gc => (hi.2 _ gc).trans win
  apply s.no
  refine three_test s.deck s.nn s.clear s.inr s.knr s.jnr it fw.path ur.path
    (Or.inr (fw.exclude s.srcI s.ik)) (Or.inr (ur.exclude s.srcI s.ij))
    (Or.inr (ur.exclude s.srcK s.kj)) hr pay fw.gain.le ur.gain.le ?_
    (s.deck.safe_pair hr s.deck.peak.1 lc lh.symm) safe ?_
    (pair_pkt s.fC s.deck.pc s.fc) (pair_pkt s.uC s.deck.pd s.ud)
  · intro g
    rw [s.frame_stock,mark_two lh.symm,mark_two s.fc,mark_two s.ud]
    have := bal g
    omega
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · simpa [lh.symm,v_one] using pay _ lc
    · simpa [erase_insert_of_ne lh.symm,v_one] using win

theorem U_cone (it : Walk (Edge v ρ B) i t) : value v t {x,y,z} < v t h := by
  refine s.trial_i it s.bC s.bh ?_ s.paidU
    (fun _ _ => (v_mono v s.nn ρ (erase_subset _ _)).trans s.U_reserve.le)
  intro g
  rw [mark_three s.xy s.xz s.yz]
  omega

theorem N_cone (it : Walk (Edge v ρ B) i t) : value v t {y,b,z} < v t h := by
  refine s.trial_i it s.xC s.xh ?_ s.paidN
    (fun _ _ => (v_mono v s.nn ρ (erase_subset _ _)).trans s.N_reserve.le)
  intro g
  rw [mark_three s.by'.symm s.yz s.bz]
  omega

theorem xy_cap : value v ρ {x,y} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.U_reserve.le

theorem xz_cap : value v ρ {x,z} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.U_reserve.le

theorem yb_cap : value v ρ {y,b} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.N_reserve.le

theorem bz_cap : value v ρ {b,z} ≤ v ρ h :=
  (v_mono _ s.nn ρ (pair_subset (by simp) (by simp))).trans s.N_reserve.le

theorem debtT : Debt v C ρ B h x y b z z {x,y,b} := by
  refine ⟨s.zC,s.zh,?_,s.paidT,
    three_heads ρ s.xy s.bx.symm s.by'.symm s.xy_cap s.guard s.yb_cap⟩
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
    three_heads ρ s.bx.symm s.xz s.bz s.guard s.xz_cap s.bz_cap⟩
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


end Arena
end
#print axioms Frame.arena
#print axioms Arena.reserve
#print axioms Arena.j_U
end EFXNPlusFive.Homogeneous.Single
