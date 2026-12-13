import EFXNPlusFive.SingleEntry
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

def Bid (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (T : Finset G) :=
  ∃ t, t ≠ ρ ∧ value v t (B t) < value v t T

theorem Via.bid (h : Via v ρ B r T) : Bid v ρ B T := by
  obtain ⟨t,dem,_⟩ := h
  exact ⟨t,dem⟩

theorem Bid.via (h : Bid v ρ B T) (clr : Clear (Edge v ρ B))
    (only : Only v ρ B r T) : Via v ρ B r T := by
  obtain ⟨t,tn,win⟩ := h
  exact ⟨t,⟨tn,win⟩,only.path clr ⟨tn,win⟩⟩

theorem not_bid (h : ¬Bid v ρ B T) : SeatsPay v ρ B T :=
  fun t tn => le_of_not_gt (fun win => h ⟨t,tn,win⟩)

namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem noJ : ¬Via v ρ B j {u,z} := by
  rintro ⟨t,⟨tn,win⟩,jt⟩
  obtain ⟨q,w,qk,xw⟩ := s.flip.X
  obtain ⟨m,qm,Xk⟩ := pair_mate s.srcK.2.2 qk
  obtain ⟨qc,mc,_,_,_,_,qd,_⟩ := s.deck.pair_info s.knr Xk qm
  have bm := s.deck.no_cross s.ik s.bi (show m ∈ B k by simp [Xk])
  obtain ⟨a,fa⟩ := s.V
  refine s.opt.ban3 s.deck s.jnr s.inr s.knr tn xw.away fa.away jt xw.path fa.path
    (Or.inr (xw.exclude s.srcJ s.ij.symm)) (Or.inr (fa.exclude s.srcJ s.kj.symm))
    (Or.inr (fa.exclude s.srcI s.ik)) s.bC mc bm
    (pair_pkt s.uC s.zC s.uz) (pair_pkt qc s.deck.pd qd) (pair_pkt s.fC s.deck.pc s.fc)
    win xw.gain fa.gain ?_
  intro g
  rw [s.Xi,s.Xj,Xk,mark_two s.uz,mark_two qd,mark_two s.fc,
    mark_two s.ub,mark_two qm,mark_two s.fz]
  omega

theorem noL : ¬Via v ρ B k {f,b} := by
  rintro ⟨t,⟨tn,win⟩,kt⟩
  obtain ⟨q,w,qk,xw⟩ := s.X
  obtain ⟨m,qm,Xk⟩ := pair_mate s.srcK.2.2 qk
  obtain ⟨qc,mc,_,_,qc',_⟩ := s.deck.pair_info s.knr Xk qm
  have mz := s.deck.no_cross s.kj (show m ∈ B k by simp [Xk]) s.zj
  obtain ⟨a,ua⟩ := s.flip.U
  refine s.opt.ban3 s.deck s.knr s.inr s.jnr tn xw.away ua.away kt xw.path ua.path
    (Or.inr (xw.exclude s.srcK s.ik.symm)) (Or.inr (ua.exclude s.srcK s.kj))
    (Or.inr (ua.exclude s.srcI s.ij)) mc s.zC mz
    (pair_pkt s.fC s.bC s.bf.symm) (pair_pkt qc s.deck.pc qc') (pair_pkt s.uC s.deck.pd s.ud)
    win xw.gain ua.gain ?_
  intro g
  rw [s.Xi,s.Xj,Xk,mark_two s.bf.symm,mark_two qc',mark_two s.ud,
    mark_two s.ub,mark_two qm,mark_two s.fz]
  omega

theorem X_of_S (bid : Bid v ρ B {x,b,z}) : ∃ t, Arc v C ρ B h c x i k t := by
  obtain ⟨q,t,_,e⟩ := s.X
  rcases s.wide with paid|sole
  · obtain ⟨r,rn,win⟩ := bid
    exact (win.not_ge (paid _ rn)).elim
  · exact ⟨t,sole _ _ e.away (Or.inl e.req) ▸ e⟩

theorem noN (bid : Bid v ρ B {x,b,z}) : ¬Via v ρ B k {f,y} := by
  rintro ⟨t,⟨tn,win⟩,kt⟩
  obtain ⟨w,xw⟩ := s.X_of_S bid
  obtain ⟨a,ua⟩ := s.flip.U
  refine s.opt.ban3 s.deck s.knr s.inr s.jnr tn xw.away ua.away kt xw.path ua.path
    (Or.inr (xw.exclude s.srcK s.ik.symm)) (Or.inr (ua.exclude s.srcK s.kj))
    (Or.inr (ua.exclude s.srcI s.ij)) s.bC s.zC s.bz
    (pair_pkt s.fC s.yC s.yf.symm) (pair_pkt s.xC s.deck.pc s.xc) (pair_pkt s.uC s.deck.pd s.ud)
    win xw.gain ua.gain ?_
  intro g
  rw [s.Xi,s.Xj,s.Xk,mark_two s.yf.symm,mark_two s.xc,mark_two s.ud,
    mark_two s.ub,mark_two s.xy,mark_two s.fz]
  omega

theorem onlyJ (via : Via v ρ B j {x,y,b}) : Only v ρ B k {u,z} := by
  intro r rn src buyer
  by_contra rk
  have rj : r ≠ j := fun e => s.noJ (e ▸ buyer)
  obtain ⟨t,dem,rt⟩ := buyer
  obtain ⟨a,req,ja⟩ := via
  obtain ⟨w,fw⟩ := s.V
  refine s.external rn src rk rj rt fw.path ja
    (Or.inr fun rw => rk (fw.origin r rn src rw))
    (Or.inr fun ra => (s.debt_origins s.debtT rn src ⟨_,req,ra⟩).elim rk rj)
    (Or.inl (fw.exclude s.srcJ s.kj.symm))
    dem.2.le fw.gain.le req.2.le s.deck.pd s.deck.flip.ch ?_
    (s.pair_covered s.uC s.zC s.uz) (s.pair_covered s.fC s.deck.pc s.fc)
    (s.debt_covered s.debtT)
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.uz,mark_two s.fc,mark_three s.xy s.bx.symm s.by'.symm,
    mark_two s.ub,mark_two s.xy,mark_two s.fz]
  omega

theorem only_extra (dt : Debt v C ρ B h x y b z l T)
    (via : Via v ρ B k T) (ban : ¬Via v ρ B k {f,l}) (fl : f ≠ l) :
    Only v ρ B j {f,l} := by
  intro r rn src buyer
  by_contra rj
  have rk : r ≠ k := fun e => ban (e ▸ buyer)
  obtain ⟨t,dem,rt⟩ := buyer
  obtain ⟨w,req,kw⟩ := via
  obtain ⟨a,ua⟩ := s.flip.U
  refine s.external rn src rk rj rt kw ua.path
    (Or.inr fun rw => (s.debt_origins dt rn src ⟨_,req,rw⟩).elim rk rj)
    (Or.inr fun ra => rj (ua.origin r rn src ra))
    (Or.inr (ua.exclude s.srcK s.kj))
    dem.2.le req.2.le ua.gain.le s.deck.pc s.deck.ch ?_
    (s.pair_covered s.fC dt.active fl) (s.debt_covered dt)
    (s.pair_covered s.uC s.deck.pd s.ud)
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two fl,mark_two s.ud,mark_two s.ub,mark_two s.xy,mark_two s.fz]
  have := dt.stock g
  omega

theorem onlyL : Only v ρ B j {f,b} :=
  s.only_extra s.debtU s.U_via s.noL s.bf.symm

theorem onlyN (via : Via v ρ B k {x,b,z}) : Only v ρ B j {f,y} :=
  s.only_extra s.debtS via (s.noN via.bid) s.yf.symm

theorem onlyB (bid : Bid v ρ B {x,b,z}) : Only v ρ B i {u,y} := by
  rintro r rn src ⟨t,⟨tn,win⟩,rt⟩
  obtain ⟨_,e⟩ := s.X_of_S bid
  obtain ⟨_,e'⟩ := s.flip.V
  exact forward_only s.deck s.opt s.pr s.nn s.no s.hc s.tri s.ik s.ij s.kj
    s.Xi s.Xk s.Xj s.ub s.xy s.fz e.away e'.away e.path e'.path e.req e'.req
    tn rn src rt win

theorem no_j_S (bid : Bid v ρ B {u,y}) : ¬Via v ρ B j {x,b,z} := by
  intro vs
  have only := s.onlyB vs.bid
  obtain ⟨t,dt,it⟩ := bid.via s.clear only
  obtain ⟨a,da,ja⟩ := vs
  obtain ⟨w,fw⟩ := s.V
  have hr := in_packet s.nn ρ (show h ∈ ({h,d} : Finset G) by simp)
  apply s.no
  refine s.deck.fill3 s.nn s.clear s.inr s.knr s.jnr dt.1 fw.away da.1
    it fw.path ja (Or.inr (fw.exclude s.srcI s.ik))
    (Or.inl (only.miss s.srcJ s.ij.symm dt)) (Or.inl (fw.exclude s.srcJ s.kj.symm))
    hr dt.2.le fw.gain.le da.2.le ?_ (s.deck.safe_pair hr s.deck.peak.1 s.deck.pd s.deck.flip.ch.symm)
    (s.deck.safe_pair hr s.uC s.yC s.uy) (s.deck.safe_pair hr s.fC s.deck.pc s.fc)
    (fun r g gt => lift_cost ((s.debtS.cap _ gt).trans hr) (fun n nn => s.paidS n nn _ gt) r)
  intro g
  rw [s.frame_stock,mark_three s.bx.symm s.xz s.bz,mark_two s.deck.flip.ch.symm,
    mark_two s.uy,mark_two s.fc]
  omega

theorem J_blocks_L (bid : Bid v ρ B {u,z}) : SeatsPay v ρ B {f,b} := by
  intro r rn
  by_contra! back
  obtain ⟨a,an,win⟩ := bid
  obtain ⟨_,e⟩ := s.U
  obtain ⟨_,e'⟩ := s.V
  obtain ⟨l,w,lk,lw⟩ := s.flip.X
  obtain ⟨m,lm,km⟩ := pair_mate s.srcK.2.2 lk
  exact reciprocal_not_both s.deck s.opt s.pr s.nn s.no s.hc s.tri.rotate.rotate
    s.ij.symm s.kj.symm s.ik s.Xj s.Xi km s.fz s.ub lm e.away lw.away e'.away
    e.path lw.path e'.path e.req lw.req e'.req rn an back win

theorem XjB_cap (bid : Bid v ρ B {u,z}) : value v ρ {f,z,b} < v ρ h := by
  have L := s.J_blocks_L bid
  have paid : Paid v ρ B {f,z,b} := by
    intro r rn
    apply three_heads r s.fz s.bf.symm s.bz.symm
    · rw [← s.Xj]; exact source_pays s.srcJ.2.1 s.jnr _ rn
    · exact L r rn
    · rw [pair_comm]; exact s.safeBZ r rn
  by_contra! hr
  obtain ⟨l,t,lk,lt'⟩ := s.X
  obtain ⟨a,ua⟩ := s.flip.U
  obtain ⟨m,lm,keq⟩ := pair_mate s.srcK.2.2 lk
  obtain ⟨lc,_,_,_,lc',_⟩ := s.deck.pair_info s.knr keq lm
  apply s.no
  refine s.deck.fill2 s.nn s.clear s.inr s.jnr lt'.away ua.away lt'.path ua.path
    (lt'.exclude s.srcJ s.ij.symm) hr (lt'.swap lc lc' s.deck.ch.symm).le ua.gain.le ?_
    (paid.reserve s.nn) (s.deck.safe_pair hr s.deck.peak.1 s.deck.pc s.deck.ch.symm)
    (s.deck.safe_pair hr s.uC s.deck.pd s.ud)
  intro g
  rw [s.Xi,s.Xj,mark_three s.fz s.bf.symm s.bz.symm,
    mark_two s.deck.ch.symm,mark_two s.ud,mark_two s.ub,mark_two s.fz]
  omega

theorem XiY_cap (bid : Bid v ρ B {x,b,z}) (nb : ¬Bid v ρ B {u,y}) :
    value v ρ {u,b,y} < v ρ h := by
  have paid : Paid v ρ B {u,b,y} := by
    intro r rn
    apply three_heads r s.ub s.uy s.by'
    · rw [← s.Xi]; exact source_pays s.srcI.2.1 s.inr _ rn
    · exact not_bid nb r rn
    · exact s.safeBY r rn
  by_contra! hr
  obtain ⟨t,xt⟩ := s.X_of_S bid
  obtain ⟨w,fw⟩ := s.flip.V
  have jz : value v j (B j) ≤ value v j {h,z} := by
    rw [s.Xj,v_two _ _ s.fz,v_two _ _ s.zh.symm]
    exact add_le_add (s.highJ.2 _ s.fC) le_rfl
  apply s.no
  refine s.deck.fill3 s.nn s.clear s.inr s.knr s.jnr xt.away fw.away s.jnr
    xt.path fw.path (show Walk (Edge v ρ B) j j from .refl)
    (Or.inr (fw.exclude s.srcI s.ik)) (Or.inl (xt.exclude s.srcJ s.ij.symm))
    (Or.inl (fw.exclude s.srcJ s.kj.symm)) hr xt.gain.le fw.gain.le jz ?_
    (paid.reserve s.nn) (s.deck.safe_pair hr s.xC s.deck.pc s.xc)
    (s.deck.safe_pair hr s.fC s.deck.pd s.fd) (s.deck.safe_pair hr s.deck.peak.1 s.zC s.zh.symm)
  intro g
  rw [s.frame_stock,mark_three s.ub s.uy s.by',mark_two s.xc,mark_two s.fd,mark_two s.zh.symm]
  omega

end Arena
end
#print axioms Arena.onlyJ
#print axioms Arena.onlyL
#print axioms Arena.onlyN
#print axioms Arena.no_j_S
#print axioms Arena.XjB_cap
#print axioms Arena.XiY_cap
end EFXNPlusFive.Homogeneous.Single
