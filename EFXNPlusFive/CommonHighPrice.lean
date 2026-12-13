import EFXNPlusFive.CommonHighSecond

/-! The genuine exterior bare supply closes the last reverse-price
case. This proves both arm bounds even if just one was disputed
at the original prices. -/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q J R : Finset G} {O A B D : I → Finset G}
  {h u g a b x y z : G} {p t m k i j r : I} {rank : I → ℕ} {σ τ : Equiv.Perm I}

namespace First
variable (s : First v C rank O p t m k h u g a b A σ J B τ)
include s

theorem bare_end (d : Fold (O t) b J ({x,y} : Finset G)) (xy : x ≠ y)
    (pay : Early.Guarded v B {x,a,g}) (src : OuterSource v O p B r)
    (move : Slide v O p B D r {x,a,g}) (zc : z ∉ C) (old : B r = {z}) :
    Low v k h a b g := by
  obtain ⟨jc,_,_,stock⟩ := s.reduced d xy
  obtain ⟨jl,_,zl⟩ := s.setup.bare_new s.award.pose stock src zc old move jc pay k s.path
  have cheap := (atom_le s.trial.nn k (show z ∈ ({z,y} : Finset G) by simp)).trans_lt zl
  have lo (Q : Finset G) (sub : Q ⊂ ({a,g} ∪ ({x,y} : Finset G))) (size : 2 ≤ Q.card)
      (whole : Whole v B Q) : value v k Q < v k h := by
    apply lt_of_not_ge
    intro high
    obtain ⟨w,_,hstock⟩ := s.setup.choose_stock (s.new_parts d) jc.ge sub size
    have guard : Early.Guarded v B Q :=
      fun i w hw => (self_heads s.trial.nn i _ w hw).trans (whole i)
    exact s.setup.prepad s.award.pose hstock src zc old s.paid_j guard s.path high
      (cheap.le.trans high) (fun u hu => (s.setup.pair_heads_at s.jc jc k u hu).trans high)
  obtain ⟨wa,_,wg⟩ := s.release d.rsub d.dis
  have xt := d.rsub (show x ∈ ({x,y} : Finset G) by simp)
  have xa : x ≠ a := fun e => s.at' (e ▸ xt)
  have xg := s.xg xt
  have ag : ({a,g} : Finset G) ⊂ {a,g} ∪ ({x,y} : Finset G) :=
    ⟨subset_union_left,fun back => (show x ∉ ({a,g} : Finset G) by simp [xa,xg])
      (back (by simp))⟩
  have ar : insert a ({x,y} : Finset G) ⊂ {a,g} ∪ ({x,y} : Finset G) := by
    refine ⟨insert_subset (by simp) subset_union_right,fun back => ?_⟩
    have mem : g ∈ insert a ({x,y} : Finset G) := back (by simp)
    exact s.gt (d.rsub ((mem_insert.mp mem).resolve_left s.ac.symm))
  have gr : insert g ({x,y} : Finset G) ⊂ {a,g} ∪ ({x,y} : Finset G) := by
    refine ⟨insert_subset (by simp) subset_union_right,fun back => ?_⟩
    have mem : a ∈ insert g ({x,y} : Finset G) := back (by simp)
    exact s.at' (d.rsub ((mem_insert.mp mem).resolve_left s.ac))
  exact d.squeeze s.ab s.bc s.at' s.gt s.high jl
    (lo _ ag (card_pair s.ac).ge s.paid_a)
    (lo _ ar ((card_pair xy).ge.trans (card_le_card (subset_insert _ _))) (wa.up s.award.pose.rise))
    (lo _ gr ((card_pair xy).ge.trans (card_le_card (subset_insert _ _))) (wg.up s.award.pose.rise))

theorem prices : Low v k h a b g := by
  obtain ⟨R,d,_,_⟩ := s.folded
  have parts := s.new_parts d
  rcases s.award.pose.proper_request s.setup.state.toSelected s.trial.nn s.paid_j
      (s.setup.guard_m s.award.pose.rise) s.inside _ parts.core_middle
      (fun q sub card => parts.into s.award.width card s.setup.two.ge sub) with
    done|⟨Q,i,r,D,sub,_,pay,_,bid,src,step,who⟩
  · exact s.guarded_end d done
  obtain ⟨x,y,xy,rfl,rfl⟩ := s.shape d sub bid
  rcases who with active|⟨z,zc,old,_⟩
  · exact s.active_end d xy pay src step active
  exact s.bare_end d xy pay src step zc old

end First

namespace Frame
variable (s : Frame v C rank O p t m k h u g)
include s

theorem low (arms : O p = {a,b}) (want : value v i (O i) < value v i {a,g}) :
    Low v k h a b g := by
  rcases s.basis with conflict|⟨pp,offer⟩
  case inr =>
    rw [arms] at pp
    exact ⟨pp,offer a (by simp [arms]),offer b (by simp [arms])⟩
  obtain ⟨A,σ,pose⟩ := s.start (by simp [arms]) want
  obtain ⟨J,B,τ,award⟩ := s.force arms pose
  exact (show First v C rank O p t m k h u g a b A σ J B τ from
    ⟨s,arms,⟨i,want⟩,conflict,pose,award⟩).prices

/-- The three relevant deletion prices at k, not a claim about
the whole p cone. -/
theorem prices :
    value v k (O p) < v k h ∧ ∀ a ∈ O p, value v k {a,g} < v k h := by
  obtain ⟨_,_,a,ha,i,_,_,_,want,_⟩ := s.layout.low_sources
  obtain ⟨b,hb⟩ := card_eq_one.mp (show ((O p).erase a).card = 1 by
    rw [card_erase_of_mem ha,s.pair])
  have arms : O p = {a,b} := by rw [← hb,insert_erase ha]
  obtain ⟨ab,ag,bg⟩ := s.low arms want
  rw [arms]
  refine ⟨ab,?_⟩
  intro x hx
  rcases mem_insert.mp hx with e|e
  · rwa [e]
  rwa [mem_singleton.mp e]

theorem all_heads : Heads v k (insert g (O p)) (v k h) :=
  pad_heads s.trial.nn s.pair s.prices.1.le (fun y hy => (s.prices.2 y hy).le)

end Frame
#print axioms Frame.prices
#print axioms Frame.all_heads
end EFXNPlusFive.CommonHigh
