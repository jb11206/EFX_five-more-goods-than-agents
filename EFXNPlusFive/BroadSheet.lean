import EFXNPlusFive.BroadFloor

/-! Named arm inventory and invariant original-price comparisons for
the broad market. Swapping arms never changes the physical selection. -/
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

theorem flip : Sheet v C h ρ B d c p i k j u b x y f z :=
  ⟨s.toTwin.flip,s.Xi,s.Xk,s.Xj,s.ou.flip⟩

theorem swap : Sheet v C h ρ B c d p i k j u b y x f z :=
  ⟨s.toTwin,s.Xi,s.Xk.trans (pair_comm x y),s.Xj,s.ou⟩

theorem other : Sheet v C h ρ B c d p i k j u b x y z f :=
  ⟨s.toTwin,s.Xi,s.Xk,s.Xj.trans (pair_comm f z),s.ou⟩

theorem pivot (ob : Offered v ρ B c d i b) : Sheet v C h ρ B c d p i k j b u x y f z :=
  ⟨s.toTwin,s.Xi.trans (pair_comm u b),s.Xk,s.Xj,ob⟩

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


theorem ox : Offered v ρ B c d k x := s.broad s.bk s.xk
theorem oy : Offered v ρ B c d k y := s.swap.ox
theorem ov : Offered v ρ B c d j f := s.rotate.broad s.bj s.fj
theorem oz : Offered v ρ B c d j z := s.other.ov
theorem ob (bi : ¬Sole v ρ B c d i) : Offered v ρ B c d i b :=
  s.rotate.rotate.broad bi s.bi

theorem oU (bid : Bid v ρ B {u,d}) : ∃ t, PhysicalOffer v C h ρ B d j i u t := by
  obtain ⟨t,tn,win⟩ := bid
  exact ⟨t,s.rotate.rotate.flip.witness tn ⟨s.ui,win⟩⟩

theorem oV (bid : Bid v ρ B {f,c}) : ∃ t, PhysicalOffer v C h ρ B c k j f t := by
  obtain ⟨t,tn,win⟩ := bid
  exact ⟨t,s.rotate.witness tn ⟨s.fj,win⟩⟩

theorem both (bu : Bid v ρ B {u,d}) (bf : Bid v ρ B {f,c}) :
    BroadFrame v C h ρ B c d p i k j u b x y f z :=
  ⟨s.toCycleFrame,s.Xi,s.Xk,s.Xj,s.highI,s.highK,s.highJ,s.gen,s.bk,s.oU bu,s.oV bf⟩

theorem onlyP : Only v ρ B j {u,d} := by
  rintro r rn src ⟨t,⟨tn,win⟩,rt⟩
  exact (s.rotate.rotate.flip.witness tn (show ProtectedStop.Request v B d u i t from
    ⟨s.ui,win⟩)).only _ rn src rt

theorem onlyK : Only v ρ B k {f,c} := by
  rintro r rn src ⟨t,⟨tn,win⟩,rt⟩
  exact (s.rotate.witness tn (show ProtectedStop.Request v B c f j t from
    ⟨s.fj,win⟩)).only _ rn src rt

theorem onlyX : Only v ρ B i {x,c} := by
  rintro r rn src ⟨t,⟨tn,win⟩,rt⟩
  exact (s.witness tn (show ProtectedStop.Request v B c x k t from
    ⟨s.xk,win⟩)).only _ rn src rt

theorem u_bids (si : Sole v ρ B c d i) : Bid v ρ B {u,d} := by
  obtain ⟨g,t,a⟩ := s.rotate.rotate.flip.offer
  obtain ⟨m,band⟩ := si
  obtain ⟨_,tn,req⟩ := s.ou
  have gu := (band _ _ a.tn (Or.inr a.req)).trans (band _ _ tn req).symm
  exact ⟨t,a.tn,gu ▸ a.req.2⟩

theorem u_else (no : ¬Bid v ρ B {u,d}) : Offered v ρ B c d i b :=
  s.ob (fun si => no (s.u_bids si))

theorem b_absent (si : Sole v ρ B c d i) : ¬Bid v ρ B {b,c} := by
  rintro ⟨a,an,win⟩
  obtain ⟨m,band⟩ := si
  obtain ⟨_,tn,req⟩ := s.ou
  exact s.ub ((band _ _ tn req).trans (band _ _ an (Or.inl ⟨s.bi,win⟩)).symm)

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


theorem safeF : SeatsPay v ρ B {x,f} := s.other.safeZ
theorem safeBF : SeatsPay v ρ B {b,f} := s.other.safeBZ
theorem safeUX (ob : Offered v ρ B c d i b) : SeatsPay v ρ B {u,x} := by
  rw [pair_comm]
  exact (s.pivot ob).safeB

theorem safeUZ (ob : Offered v ρ B c d i b) : SeatsPay v ρ B {u,z} :=
  (s.pivot ob).safeBZ

theorem safeI : SeatsPay v ρ B {u,b} := by
  rw [← s.Xi]; exact source_pays s.srcI.2.1 s.inr

theorem safeJ : SeatsPay v ρ B {f,z} := by
  rw [← s.Xj]; exact source_pays s.srcJ.2.1 s.jnr

theorem safePads : SeatsPay v ρ B {c,d} := s.opt.pads s.deck s.nn s.no

end Sheet
end EFXNPlusFive.Homogeneous.Broad
