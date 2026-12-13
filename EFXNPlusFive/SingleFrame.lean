import EFXNPlusFive.ProtectedSingle
import EFXNPlusFive.ProtectedClose

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous.Single
open Finset Quartet ProtectedStop
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}

/-- A genuine two-colour triangle. All three slots have just one
offered arm. The target k may be high or may have x as its own top. -/
structure Frame (v : I → G → ℝ) (C : Finset G) (ρ : I) (B : I → Finset G)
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
  soleK : ∀ t g, t ≠ ρ → (Request v B c g k t ∨ Request v B d g k t) → g = x
  soleJ : ∀ t g, t ≠ ρ → (Request v B c g j t ∨ Request v B d g j t) → g = f
  safeB : ∀ i, i ≠ ρ → value v i {x,b} ≤ value v i (B i)
  safeZ : ∀ i, i ≠ ρ → value v i {x,z} ≤ value v i (B i)

structure Arc (v : I → G → ℝ) (C : Finset G) (ρ : I) (B : I → Finset G)
    (h d x : G) (a i t : I) : Prop where
  away : t ≠ ρ
  path : Walk (Edge v ρ B) a t
  req : Request v B d x i t
  high : Top v C t h
  bare : ∃ g ∉ C, B t = {g}
  origin : ∀ r, r ≠ ρ → Source v ρ B r → Walk (Edge v ρ B) r t → r = a

theorem Arc.gain (e : Arc v C ρ B h d x a i t) :
    value v t (B t) < value v t {x,d} := e.req.2

theorem Arc.exclude (e : Arc v C ρ B h d x a i t)
    (src : PairSource v ρ B r) (ra : r ≠ a) :
    ¬Walk (Edge v ρ B) r t :=
  fun path => ra (e.origin _ src.1 src.2.1 path)

theorem Arc.swap (e : Arc v C ρ B h d x a i t) (xc : x ∈ C)
    (xd : x ≠ d) (hd : h ≠ d) : value v t (B t) < value v t {h,d} := by
  have win := e.gain
  rw [v_two _ _ xd] at win
  rw [v_two _ _ hd]
  exact win.trans_le (add_le_add (e.high.2 _ xc) le_rfl)

theorem exact_arc (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d i k j) (ik : i ≠ k) (ij : i ≠ j) (kj : k ≠ j)
    (tn : t ≠ ρ) (req : Request v B c u i t) : Arc v C ρ B h c u j i t := by
  have hi := (tri false).1.1
  obtain ⟨high,bare,ban⟩ := actual_high_bare s o pr nn no hc tri ik ij kj hi tn req
  refine ⟨tn,req_from_predecessor s o pr nn no hc tri ik ij kj tn req,req,high,bare,?_⟩
  intro r rn src path
  have rs : PairSource v ρ B r := by
    rcases s.form r rn with ⟨g,gn,eq⟩ | hh
    · exact (ban r g rn src eq gn path).elim
    · exact ⟨rn,src,hh.1⟩
  let E (q : Bool) := Mixed v ρ B (if q then d else c)
  have toI (q : Bool) : E q j i ∧ E q k j ∧ E q i k :=
    ⟨(tri q).2.2,(tri q).2.1,(tri q).1⟩
  exact only_origin (two_colour s o hc) toI false
    (show E false r i from ⟨rs,hi,u,t,tn,path,req⟩)

namespace Frame

variable (s : Frame v C ρ B h c d p i k j u b x y f z)
include s

theorem flip : Frame v C ρ B h d c p i k j u b x y f z :=
  ⟨s.deck.flip,s.opt,s.pr,s.nn,s.no,s.hc,s.gen,s.tri.flip,s.ik,s.ij,s.kj,s.Xi,s.Xk,s.Xj,
    s.highI,s.highJ,s.topK,fun _ _ tn h => s.soleI _ _ tn h.symm,
    fun _ _ tn h => s.soleK _ _ tn h.symm,fun _ _ tn h => s.soleJ _ _ tn h.symm,s.safeB,s.safeZ⟩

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
theorem X : ∃ t, Arc v C ρ B h c x i k t := by
  obtain ⟨_,_,l,t,tn,_,req⟩ : Mixed v ρ B c i k := (s.tri false).1
  exact ⟨t,s.x_arc tn (s.soleK _ _ tn (Or.inl req) ▸ req)⟩
theorem V : ∃ t, Arc v C ρ B h c f k j t := by
  obtain ⟨_,_,l,t,tn,_,req⟩ : Mixed v ρ B c k j := (s.tri false).2.1
  exact ⟨t,s.f_arc tn (s.soleJ _ _ tn (Or.inl req) ▸ req)⟩

omit s in
theorem of_low (dck : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (gen : ∀ i, Function.Injective (value v i))
    (tri : Cycle v ρ B c d k j i) (kj : k ≠ j) (ki : k ≠ i) (ji : j ≠ i)
    (low : LowTriangleBank v C ρ B h c d k j i x y f z u b) :
    Frame v C ρ B h c d p i k j u b x y f z :=
  ⟨dck,o,pr,nn,no,hc,gen,tri.rotate.rotate,ki.symm,ji.symm,kj,
    low.pj,low.pa,low.pb,low.highJ,low.highB,Or.inr low.firstTop,
    low.soleJ,low.soleA,low.soleB,low.safeJ,low.safeB⟩

theorem frame_stock (l : G) :
    bit h l + mark (B i) l + mark (B k) l + mark (B j) l + bit c l + bit d l =
    bit h l + bit u l + bit b l + bit x l + bit y l + bit f l + bit z l + bit c l + bit d l := by
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz]
  omega

theorem cross_origin (tn : t ≠ ρ) (win : value v t (B t) < value v t {u,y})
    (rn : r ≠ ρ) (src : Source v ρ B r) (path : Walk (Edge v ρ B) r t) : r = i := by
  obtain ⟨_,e⟩ := s.X
  obtain ⟨_,e'⟩ := s.flip.V
  exact forward_only s.deck s.opt s.pr s.nn s.no s.hc s.tri s.ik s.ij s.kj
    s.Xi s.Xk s.Xj s.ub s.xy s.fz e.away e'.away e.path e'.path e.req e'.req
    tn rn src path win

theorem cross_path (tn : t ≠ ρ) (win : value v t (B t) < value v t {u,y}) :
    Walk (Edge v ρ B) i t := by
  obtain ⟨r,rn,src,path⟩ := ordinary_origin s.clear tn
  exact s.cross_origin tn win rn src path ▸ path

theorem safeBZ (a : I) (an : a ≠ ρ) : value v a {b,z} ≤ value v a (B a) := by
  obtain ⟨_,e⟩ := s.V
  obtain ⟨_,e'⟩ := s.U
  exact backward_mate_paid s.deck s.opt s.pr s.nn s.no s.hc s.tri s.ik s.ij s.kj
    s.Xi (s.Xj.trans (pair_comm f z)) s.ub s.fz.symm e.away e'.away e.path e'.path
    e.req e'.req a an

theorem safeBY (a : I) (an : a ≠ ρ) : value v a {b,y} ≤ value v a (B a) := by
  obtain ⟨_,e⟩ := s.X
  obtain ⟨_,e'⟩ := s.U
  exact forward_mate_paid s.deck s.opt s.pr s.nn s.no s.hc s.tri s.ik s.ij s.kj
    s.Xi (s.Xk.trans (pair_comm x y)) s.ub s.xy.symm e.away e'.away e.path e'.path
    e.req e'.req a an

theorem safeYZ (a : I) (an : a ≠ ρ) : value v a {y,z} ≤ value v a (B a) := by
  obtain ⟨_,e⟩ := s.V
  obtain ⟨_,e'⟩ := s.X
  exact forward_mate_paid s.deck s.opt s.pr s.nn s.no s.hc s.tri.rotate s.kj s.ik.symm s.ij.symm
    s.Xk (s.Xj.trans (pair_comm f z)) s.xy s.fz.symm e.away e'.away e.path e'.path
    e.req e'.req a an

theorem safeXY (a : I) (an : a ≠ ρ) : value v a {x,y} ≤ value v a (B a) := by
  rw [← s.Xk]; exact source_pays s.srcK.2.1 s.knr a an

theorem safeS : Safe v (cost v ρ B {x,b,z}) {x,b,z} :=
  safe_three s.bx.symm s.xz s.bz
    (lift_cost (v_mono _ s.nn _ (pair_subset (by simp) (by simp))) s.safeB)
    (lift_cost (v_mono _ s.nn _ (pair_subset (by simp) (by simp))) s.safeZ)
    (lift_cost (v_mono _ s.nn _ (pair_subset (by simp) (by simp))) s.safeBZ)

/-- The actual forward cross buyer gives the stronger reserve test
x+b+z<h directly, without assuming that the predecessor is high on
any other receipt or that it is late in the selector. -/
theorem guard_S (tn : t ≠ ρ) (win : value v t (B t) < value v t {u,y}) :
    value v ρ {x,b,z} < v ρ h := by
  by_contra! hr
  obtain ⟨w,fw⟩ := s.V
  obtain ⟨r,ur⟩ := s.flip.U
  have it := s.cross_path tn win
  apply s.no
  refine s.deck.fill3 s.nn s.clear s.inr s.knr s.jnr tn fw.away ur.away
    it fw.path ur.path (Or.inr (fw.exclude s.srcI s.ik)) (Or.inr (ur.exclude s.srcI s.ij))
    (Or.inr (ur.exclude s.srcK s.kj))
    hr win.le fw.gain.le (ur.swap s.uC s.ud s.deck.flip.ch.symm).le ?_ s.safeS
    (s.deck.safe_pair hr s.uC s.yC s.uy)
    (s.deck.safe_pair hr s.fC s.deck.pc s.fc)
    (s.deck.safe_pair hr s.deck.peak.1 s.deck.pd s.deck.flip.ch.symm)
  intro l
  rw [s.frame_stock,mark_three s.bx.symm s.xz s.bz,mark_two s.uy,mark_two s.fc,
    mark_two s.deck.flip.ch.symm]
  omega

theorem guard (need : ∃ r, r ≠ ρ ∧ value v r (B r) < value v r {u,y}) :
    value v ρ {x,b} < v ρ h := by
  obtain ⟨r,rn,win⟩ := need
  exact (v_mono v s.nn ρ (pair_subset (by simp) (by simp))).trans_lt (s.guard_S rn win)

end Frame
end
#print axioms Frame.of_low
#print axioms Frame.safeS
#print axioms Frame.guard
end EFXNPlusFive.Homogeneous.Single
