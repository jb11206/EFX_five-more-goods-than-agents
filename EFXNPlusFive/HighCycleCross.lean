import EFXNPlusFive.HighCycleBare
import EFXNPlusFive.SingleGuard

/-! Priced cross claims before a safe target has been chosen. A
backward claim has two possible paired origins; a bare-origin claim
is paid unless the skipped predecessor is earliest. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet
set_option linter.unusedSectionVars false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t a w : I} {B : I → Finset G}
  {h c d u b x y f z g : G} {p : I → ℕ}

/-- Actual root labels, with the same single pivot offered at each pad. -/
structure SingleStock (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I) (B : I → Finset G)
    (c d : G) (p : I → ℕ) (i k j : I) (u b x y f z : G) : Prop
    extends CycleFrame v C h ρ B c d p i k j where
  Xi : B i = {u,b}
  Xk : B k = {x,y}
  Xj : B j = {f,z}
  hi : Top v C i h
  hk : Top v C k h
  hj : Top v C j h
  gen : ∀ r, Function.Injective (value v r)
  soleI : ∀ t g, t ≠ ρ → (Request v B c g i t ∨ Request v B d g i t) → g = u
  soleK : ∀ t g, t ≠ ρ → (Request v B c g k t ∨ Request v B d g k t) → g = x
  soleJ : ∀ t g, t ≠ ρ → (Request v B c g j t ∨ Request v B d g j t) → g = f

def Wanted (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (Y : Finset G) : Prop :=
  ∃ t, t ≠ ρ ∧ value v t (B t) < value v t Y

def Via (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (r : I) (Y : Finset G) : Prop :=
  ∃ t, Walk (Edge v ρ B) r t ∧ value v t (B t) < value v t Y

def BareVia (v : I → G → ℝ) (C : Finset G) (ρ : I) (B : I → Finset G)
    (Y : Finset G) : Prop :=
  ∃ r q t, r ≠ ρ ∧ Source v ρ B r ∧ B r = {q} ∧ q ∉ C ∧
    (∀ m, PairSource v ρ B m → r ≠ m) ∧
    Walk (Edge v ρ B) r t ∧ value v t (B t) < value v t Y

namespace SingleStock
variable (s : SingleStock v C h ρ B c d p i k j u b x y f z)
include s

theorem flip : SingleStock v C h ρ B d c p i k j u b x y f z :=
  ⟨s.toCycleFrame.flip,s.Xi,s.Xk,s.Xj,s.hi,s.hk,s.hj,s.gen,
    fun _ _ tn hr => s.soleI _ _ tn hr.symm,fun _ _ tn hr => s.soleK _ _ tn hr.symm,
    fun _ _ tn hr => s.soleJ _ _ tn hr.symm⟩

theorem rotate : SingleStock v C h ρ B c d p k j i x y f z u b :=
  ⟨s.toCycleFrame.rotate,s.Xk,s.Xj,s.Xi,s.hk,s.hj,s.hi,s.gen,s.soleK,s.soleJ,s.soleI⟩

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


theorem X : ∃ t, PhysicalOffer v C h ρ B c i k x t := by
  obtain ⟨g,t,offer⟩ := s.toCycleFrame.offer
  exact ⟨t,s.soleK t g offer.tn (Or.inl offer.req) ▸ offer⟩

theorem V : ∃ t, PhysicalOffer v C h ρ B c k j f t := s.rotate.X

theorem U : ∃ t, PhysicalOffer v C h ρ B c j i u t := s.rotate.rotate.X

theorem stock (l : G) :
    mark (B i) l + mark (B k) l + mark (B j) l + bit c l + bit d l =
    bit u l + bit b l + bit x l + bit y l + bit f l + bit z l + bit c l + bit d l := by
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz]
  omega

theorem safe (bpaid : ¬ Wanted v ρ B {x,b}) (zpaid : ¬ Wanted v ρ B {x,z}) :
    Single.Frame v C ρ B h c d p i k j u b x y f z :=
  ⟨s.deck,s.opt,s.pr,s.nn,s.no,s.hc,s.gen,s.tri,s.ik,s.ij,s.kj,s.Xi,s.Xk,s.Xj,
    s.hi,s.hj,Or.inl s.hk,s.soleI,s.soleK,s.soleJ,
    fun a an => le_of_not_gt (fun hh => bpaid ⟨a,an,hh⟩),
    fun a an => le_of_not_gt (fun hh => zpaid ⟨a,an,hh⟩)⟩

theorem exclusive (tn : t ≠ ρ) (win : value v t (B t) < value v t {u,y})
    (rn : r ≠ ρ) (src : Source v ρ B r) (path : Walk (Edge v ρ B) r t) : r = i := by
  obtain ⟨_,a⟩ := s.X
  obtain ⟨_,a'⟩ := s.flip.V
  exact forward_only s.deck s.opt s.pr s.nn s.no s.hc s.tri s.ik s.ij s.kj
    s.Xi s.Xk s.Xj s.ub s.xy s.fz a.tn a'.tn a.path a'.path a.req a'.req
    tn rn src path win

theorem reciprocal (fore : Wanted v ρ B {u,y}) (back : Wanted v ρ B {x,b}) : False := by
  obtain ⟨_,a⟩ := s.X
  obtain ⟨_,a'⟩ := s.flip.V
  obtain ⟨_,a''⟩ := s.U
  obtain ⟨_,tn,win⟩ := fore
  obtain ⟨_,wn,win'⟩ := back
  exact reciprocal_not_both s.deck s.opt s.pr s.nn s.no s.hc s.tri s.ik s.ij s.kj
    s.Xi s.Xk s.Xj s.ub s.xy s.fz a.tn a'.tn a''.tn a.path a'.path a''.path
    a.req a'.req a''.req tn wn win win'

/-- A backward strict claim cannot originate at the predecessor of
the pivot; that would strictly improve the original three-pair menu. -/
theorem back_miss (win : value v t (B t) < value v t {x,b}) :
    ¬ Walk (Edge v ρ B) i t := by
  intro it
  obtain ⟨_,a⟩ := s.V
  obtain ⟨_,a'⟩ := s.flip.U
  refine s.opt.ban3 s.deck s.inr s.knr s.jnr (walk_away it s.inr) a.tn a'.tn it a.path a'.path
    (Or.inr (a.avoids s.srcI s.ik)) (Or.inr (a'.avoids s.srcI s.ij))
    (Or.inr (a'.avoids s.srcK s.kj)) s.yC s.zC s.yz
    (packet_pair s.xC s.bC s.bx.symm) (packet_pair s.fC s.deck.pc s.fc)
    (packet_pair s.uC s.deck.pd s.ud) win a.req.2 a'.req.2 ?_
  intro g
  rw [s.stock,mark_two s.bx.symm,mark_two s.fc,mark_two s.ud]
  omega


theorem back_cases (wants : Wanted v ρ B {x,b}) :
    Via v ρ B k {x,b} ∨ Via v ρ B j {x,b} ∨ BareVia v C ρ B {x,b} := by
  obtain ⟨t,tn,win⟩ := wants
  obtain ⟨r,rn,rs,rt⟩ := ordinary_origin s.clear tn
  rcases s.deck.form r rn with ⟨q,qc,hr⟩|pr
  · refine Or.inr (Or.inr ⟨r,q,t,rn,rs,hr,qc,?_,rt,win⟩)
    intro m ms he
    have h₂ := ms.2.2
    rw [← he,hr,card_singleton] at h₂
    contradiction
  rcases s.roots (show PairSource v ρ B r from ⟨rn,rs,pr.1⟩) with rfl|rfl|rfl
  · exact (s.back_miss win rt).elim
  · exact Or.inl ⟨_,rt,win⟩
  · exact Or.inr (Or.inl ⟨_,rt,win⟩)

theorem bare_first (bare : BareVia v C ρ B {x,b}) : p i < p k ∧ p i < p j := by
  obtain ⟨r,q,t,rn,rs,br,qc,neq,rt,win⟩ := bare
  obtain ⟨_,a⟩ := s.V
  obtain ⟨_,a'⟩ := s.flip.U
  refine s.bare_earliest s.hi rn rs br qc rt a.path a'.path
    (Or.inr (fun h => neq _ s.srcK (a.only r rn rs h)))
    (Or.inr (fun h => neq _ s.srcJ (a'.only r rn rs h)))
    (Or.inr (a'.avoids s.srcK s.kj))
    (packet_pair s.xC s.bC s.bx.symm) (packet_pair s.fC s.deck.pc s.fc)
    (packet_pair s.uC s.deck.pd s.ud) win a.req.2 a'.req.2 s.yC s.zC s.yz s.zh ?_
  intro g
  rw [s.stock,mark_two s.bx.symm,mark_two s.fc,mark_two s.ud]
  omega

/-- With the same bare bid, simultaneous use of the predecessor
forces a *different* omitted holder to be first. -/
theorem bare_no_predecessor (bare : BareVia v C ρ B {x,b}) :
    ¬Via v ρ B i {u,z} ∧ ¬Via v ρ B i {f,y} := by
  have first := s.bare_first bare
  obtain ⟨r,q,t,rn,rs,br,qc,neq,rt,win⟩ := bare
  constructor
  · rintro ⟨w,iw,ww⟩
    obtain ⟨_,e⟩ := s.V
    have early := s.rotate.rotate.bare_earliest s.hj rn rs br qc rt iw e.path
      (Or.inl (s.back_miss win))
      (Or.inr (fun h => neq _ s.srcK (e.only r rn rs h)))
      (Or.inr (e.avoids s.srcI s.ik))
      (packet_pair s.xC s.bC s.bx.symm) (packet_pair s.uC s.zC s.uz)
      (packet_pair s.fC s.deck.pc s.fc) win ww e.req.2 s.yC s.deck.pd s.yd s.deck.flip.ch
      (by
        intro g
        rw [s.Xj,s.Xi,s.Xk,mark_two s.fz,mark_two s.ub,mark_two s.xy,
          mark_two s.bx.symm,mark_two s.uz,mark_two s.fc]
        omega)
    exact (not_lt_of_ge first.2.le) early.1
  · rintro ⟨w,iw,ww⟩
    obtain ⟨_,e⟩ := s.U
    have early := s.rotate.bare_earliest s.hk rn rs br qc rt e.path iw
      (Or.inr (fun h => neq _ s.srcJ (e.only r rn rs h)))
      (Or.inl (s.back_miss win))
      (Or.inl (e.avoids s.srcI s.ij))
      (packet_pair s.xC s.bC s.bx.symm) (packet_pair s.uC s.deck.pc s.uc)
      (packet_pair s.fC s.yC s.yf.symm) win e.req.2 ww s.zC s.deck.pd s.zd s.deck.flip.ch
      (by
        intro g
        rw [s.Xk,s.Xj,s.Xi,mark_two s.xy,mark_two s.fz,mark_two s.ub,
          mark_two s.bx.symm,mark_two s.uc,mark_two s.yf.symm]
        omega)
    exact (not_lt_of_ge first.1.le) early.2

end SingleStock
end EFXNPlusFive.Homogeneous.ProtectedStop
