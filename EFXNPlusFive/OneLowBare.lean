import EFXNPlusFive.OneLowStop
import EFXNPlusFive.ProtectedStationary

/-! A bare origin for the residual mixed pair gives an actual complete
allocation in the one-low branch. Both forms of the B shift are handled:
direct h+d, or its requested D arm+d with a stationary D re-pad. -/
namespace EFXNPlusFive.Homogeneous.OneLow
open Finset Quartet ProtectedStop

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ a b t i : I} {B : I → Finset G}
  {h c d x y : G} {p : I → ℕ}

theorem no_bare_arm (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (ord : p a < p b) {u w q : G} {r : I}
    (aB : B a = {u,w}) (uw : u ≠ w) (ni : i ≠ ρ)
    (bTop : Top v C b x) (need : value v i (B i) < value v i {u,y})
    (rn : r ≠ ρ) (src : Source v ρ B r) (rB : B r = {q}) (qC : q ∉ C)
    (other : ∀ j, PairSource v ρ B j → j ≠ b → Top v C j h) :
    ¬ Walk (Edge v ρ B) r i := by
  intro path
  have xy : x ≠ y := by
    intro he
    have hcard := z.last.2.2
    rw [z.packet,he,insert_eq_of_mem (mem_singleton_self _),card_singleton] at hcard
    omega
  obtain ⟨uc,wc,_,_,_,_,_,_⟩ := s.pair_info z.first.1 aB uw
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info z.last.1 z.packet xy
  have uy := s.no_cross z.separate (show u ∈ B a by simp [aB])
    (show y ∈ B b by simp [z.packet])
  have qw : q ≠ w := fun he => qC (he.symm ▸ wc)
  have good := good_last z s o other
  have noBt := o.no_self s z.last.1 z.buyer z.packet xy z.request.2
  have noBi := (no_AB z s o nn ord aB uw ni bTop need).2
  have noRt : ¬ Walk (Edge v ρ B) r t := fun rt =>
    good_blocks_bare s o nn no rn src rB qC z.last z.buyer rt z.request good
  have clear := o.clear s
  obtain ⟨hρ,hR⟩ := s.bare_budget nn clear no rn src rB wc qw
  have direct {j : I} (jn : j ≠ ρ) (bj : Walk (Edge v ρ B) b j)
      (needJ : value v j (B j) < value v j {h,d}) : False := by
    have noRj : ¬ Walk (Edge v ρ B) r j := fun rp =>
      (not_lt_of_ge (s.bare_h nn clear no rn src rB jn rp)) needJ
    apply no
    refine s.fill3 nn clear z.first.1 z.last.1 rn z.buyer jn ni z.path bj path
      (Or.inl noBt) (Or.inl noRt) (Or.inl noRj)
      hρ z.request.2.le needJ.le need.le ?_ hR
      (s.safe_pair hρ xc s.pc xnc) (s.safe_pair hρ s.peak.1 s.pd s.flip.ch.symm)
      (s.safe_pair hρ uc yc uy)
    intro g
    rw [aB,z.packet,rB,mark_one,mark_two uw,mark_two xy,mark_two qw,
      mark_two xnc,mark_two s.flip.ch.symm,mark_two uy]
    omega
  rcases good with ⟨j,jn,bj,hj⟩ | ⟨j,g,k,hj,kn,bk,reqJ,hgood⟩
  · exact direct jn bj hj
  have jp : j ≠ a := by
    intro he
    exact z.noPaired b k g z.last bk (he ▸ reqJ)
  obtain ⟨f,gf,jB⟩ := named_pair hj reqJ.1
  obtain ⟨gc,fc,_,fh,_,_,gd,_⟩ := s.pair_info hj.1 jB gf
  have jb : j ≠ b := fun he =>
    (o.no_self s.flip hj.1 kn jB gf reqJ.2) (he.symm ▸ bk)
  have jr : j ≠ r := fun he => by
    have hc := hj.2.2
    rw [he,rB,card_singleton] at hc
    omega
  rcases hgood with buyer | holder
  · apply direct kn bk
    have hreq := reqJ.2
    rw [v_two _ _ gd] at hreq
    rw [v_two _ _ s.flip.ch.symm]
    exact hreq.trans_le (add_le_add buyer le_rfl)
  have noRk : ¬ Walk (Edge v ρ B) r k := by
    intro rk
    have low := (o.bare_mixed s.flip nn no rn src rB hj.1 jB gf kn rk reqJ.2).2
    exact (not_lt_of_ge holder) low
  have gainJ : value v j (B j) ≤ value v j {h,f} := by
    rw [jB,v_two _ _ gf,v_two _ _ fh.symm]
    exact add_le_add holder le_rfl
  have ar : a ≠ r := fun he => by
    have hc := z.first.2.2
    rw [he,rB,card_singleton] at hc
    omega
  have br : b ≠ r := fun he => by
    have hc := z.last.2.2
    rw [he,rB,card_singleton] at hc
    omega
  apply no
  refine s.fill3_stationary nn clear z.first.1 z.last.1 rn hj.1
    z.separate ar br jp.symm jb.symm jr.symm z.buyer kn ni hj.2.1
    z.path bk path (Or.inl noBt) (Or.inl noRt) (Or.inl noRk)
    hρ z.request.2.le reqJ.2.le need.le gainJ ?_ hR
    (s.safe_pair hρ xc s.pc xnc) (s.safe_pair hρ gc s.pd gd)
    (s.safe_pair hρ uc yc uy) (s.safe_pair hρ s.peak.1 fc fh.symm)
  intro g'
  rw [aB,z.packet,rB,jB,mark_one,mark_two uw,mark_two xy,mark_two gf,mark_two qw,
    mark_two xnc,mark_two gd,mark_two uy,mark_two fh.symm]
  omega

#print axioms no_bare_arm
end EFXNPlusFive.Homogeneous.OneLow
