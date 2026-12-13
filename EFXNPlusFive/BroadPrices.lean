import EFXNPlusFive.BroadDebt

/-! Head prices when the initial chooser or a restored root may take
less than its old receipt. These compare the physical goods literally. -/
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

theorem add_three (v : I → G → ℝ) (a : I) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    value v a {x,y,z} = value v a {x,y} + v a z := by
  rw [v_two _ _ xy]
  simp [value,xy,xz,yz,add_assoc]


namespace Sheet
variable (s : Sheet v C h ρ B c d p i k j u b x y f z)
include s

theorem noJ_if (bid : Bid v ρ B {f,c}) : ¬Via v ρ B j {u,z} := by
  rintro ⟨t,⟨tn,win⟩,jt⟩
  obtain ⟨q,w,xw⟩ := s.toCycleFrame.flip.offer
  obtain ⟨m,qm,Xk⟩ := named_pair s.srcK xw.req.1
  obtain ⟨qc,mc,_,_,_,_,qd,_⟩ := s.deck.pair_info s.knr Xk qm
  have bm := s.deck.no_cross s.ik s.bi (show m ∈ B k by simp [Xk])
  obtain ⟨a,fa⟩ := s.oV bid
  refine s.opt.ban3 s.deck s.jnr s.inr s.knr tn xw.tn fa.tn jt xw.path fa.path
    (Or.inr (xw.avoids s.srcJ s.ij.symm)) (Or.inr (fa.avoids s.srcJ s.kj.symm))
    (Or.inr (fa.avoids s.srcI s.ik)) s.bC mc bm
    (pair_pkt s.uC s.zC s.uz) (pair_pkt qc s.deck.pd qd) (pair_pkt s.fC s.deck.pc s.fc)
    win xw.req.2 fa.req.2 ?_
  intro g
  rw [s.Xi,s.Xj,Xk,mark_two s.uz,mark_two qd,mark_two s.fc,
    mark_two s.ub,mark_two qm,mark_two s.fz]
  omega

theorem noJ : ¬Via v ρ B j {u,z} := by
  obtain ⟨t,tn,req|req⟩ := s.ov
  · exact s.noJ_if ⟨t,tn,req.2⟩
  · exact s.flip.noJ_if ⟨t,tn,req.2⟩

theorem i_pad : v i c ≤ v i u :=
  s.opt.arm_pad s.deck s.inr (s.Xi.trans (pair_comm u b)) s.ub.symm

theorem i_pad_b : v i c ≤ v i b := s.opt.arm_pad s.deck s.inr s.Xi s.ub

theorem j_pad : v j c ≤ v j f :=
  s.opt.arm_pad s.deck s.jnr (s.Xj.trans (pair_comm f z)) s.fz.symm

theorem i_next : v i f ≤ v i u := by
  have le := s.safeBF i s.inr
  rw [s.Xi,v_two _ _ s.bf,v_two _ _ s.ub,add_comm (v i b)] at le
  exact le_of_add_le_add_right le

theorem j_prev : v j u ≤ v j f := by
  have le : value v j {u,z} ≤ value v j (B j) :=
    le_of_not_gt (fun win => s.noJ ⟨j,⟨s.jnr,win⟩,.refl⟩)
  rw [s.Xj,v_two _ _ s.uz,v_two _ _ s.fz] at le
  exact le_of_add_le_add_right le

theorem i_slot : value v i {x,y} ≤ v i u := by
  have le := s.billT.low.le.trans (s.deck.paid i h s.deck.peak.1)
  rw [s.Xi,v_two _ _ s.ub,add_three _ _ s.xy s.bx.symm s.by'.symm] at le
  exact le_of_add_le_add_right le

theorem j_slot : value v j {x,y} ≤ v j f := by
  have le := (s.U_entry.2 _ .refl).le.trans (s.deck.paid j h s.deck.peak.1)
  rw [s.Xj,v_two _ _ s.fz,add_three _ _ s.xy s.xz s.yz] at le
  exact le_of_add_le_add_right le

theorem i_trans (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    value v i {x,z} ≤ v i u := by
  have le := (s.billS up fk).low.le.trans (s.deck.paid i h s.deck.peak.1)
  have eq : ({x,b,z} : Finset G) = {x,z,b} := by rw [pair_comm b z]
  rw [eq,s.Xi,v_two _ _ s.ub,add_three _ _ s.xz s.bx.symm s.bz.symm] at le
  exact le_of_add_le_add_right le

/-- The larger j-arm pays every crossed b+middle arm. Choose a real
offer on the complementary middle arm and an arbitrary opposite offer
at j. This does not require either offer from i in those colours. -/
theorem j_trans_if (ay : PhysicalOffer v C h ρ B d i k y a)
    (af : PhysicalOffer v C h ρ B c k j f w) : value v j {x,b} ≤ v j f := by
  have low : value v j {x,b,z} < v j h := by
    by_contra! costly
    have hr := in_packet s.nn ρ (show h ∈ ({h,u} : Finset G) by simp)
    have floor (g : G) (gc : g ∈ C) : v j g ≤ value v j {x,b,z} :=
      (s.highJ.2 _ gc).trans costly
    have xz : value v ρ {x,z} ≤ v ρ h := by
      rw [pair_comm]
      exact (s.rotate.capped_cross s.swap.Xk s.Xj s.oy s.ov).le
    have heads := three_heads ρ s.bx.symm s.xz s.bz s.guard.le xz s.bz_cap
    apply s.no
    refine three_test s.deck s.nn s.clear s.jnr s.inr s.knr
      (show Walk (Edge v ρ B) j j from .refl) ay.path af.path
      (Or.inr (ay.avoids s.srcJ s.ij.symm)) (Or.inr (af.avoids s.srcJ s.kj.symm))
      (Or.inr (af.avoids s.srcI s.ik)) hr floor ay.req.2.le af.req.2.le ?_
      (s.deck.safe_pair hr s.deck.peak.1 s.uC s.uh.symm)
      (fun m l ml => lift_cost ((heads _ ml).trans hr) (fun r rn => s.paidS r rn l ml) m)
      ?_ (pair_pkt s.yC s.deck.pd s.yd) (pair_pkt s.fC s.deck.pc s.fc)
    · intro g
      rw [s.Xj,s.Xi,s.Xk,mark_two s.fz,mark_two s.ub,mark_two s.xy,mark_two s.uh.symm,
        mark_three s.bx.symm s.xz s.bz,mark_two s.yd,mark_two s.fc]
      omega
    · exact Face.two s.uh.symm costly (floor _ s.uC)
  have le := low.le.trans (s.deck.paid j h s.deck.peak.1)
  rw [s.Xj,v_two _ _ s.fz,add_three _ _ s.bx.symm s.xz s.bz] at le
  exact le_of_add_le_add_right le

theorem j_trans : value v j {x,b} ≤ max (v j f) (v j z) := by
  have one {a : I} {d' c' : G} (s' : Sheet v C h ρ B c' d' p i k j u b x y f z)
      (ay : PhysicalOffer v C h ρ B d' i k y a) :
      value v j {x,b} ≤ max (v j f) (v j z) := by
    obtain ⟨l,w,aw⟩ := s'.rotate.offer
    have lm := aw.req.1
    rw [s.Xj,mem_insert,mem_singleton] at lm
    rcases lm with rfl|rfl
    · exact le_max_of_le_left (s'.j_trans_if ay aw)
    · exact le_max_of_le_right (s'.other.j_trans_if ay aw)
  obtain ⟨t,tn,req|req⟩ := s.oy
  · exact one s.flip (s.witness tn req)
  · exact one s (s.toCycleFrame.flip.witness tn req)

theorem j_buys_T (ff : v j f ≤ α) (fz : v j z ≤ α) : Face v j α {x,y,b} :=
  Face.three s.xy s.bx.symm s.by'.symm (s.j_slot.trans ff)
    (s.j_trans.trans (max_le ff fz)) (s.swap.j_trans.trans (max_le ff fz))

theorem i_buys_U (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c})
    (fu : v i u ≤ α) : Face v i α {x,y,z} :=
  Face.three s.xy s.xz s.yz (s.i_slot.trans fu) ((s.i_trans up fk).trans fu)
    ((s.swap.i_trans up fk).trans fu)

end Sheet
end EFXNPlusFive.Homogeneous.Broad
