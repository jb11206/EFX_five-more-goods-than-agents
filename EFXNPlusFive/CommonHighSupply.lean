import EFXNPlusFive.CommonSimultaneous

/-! The opposed arm must be supplied by an actual exterior bare
source. Use that same path to give H_g and retain J. -/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C J : Finset G} {O A B : I → Finset G}
  {h u g a b x y z : G} {p t m k i j r : I} {rank : I → ℕ} {σ τ : Equiv.Perm I}

/-- A live pre-H_g placement with all old exterior bare labels
and a particular one of those labels designated for release. -/
structure Supply (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m k : I) (h u g a b : G)
    (J : Finset G) (B : I → Finset G) (τ : Equiv.Perm I) (r : I) (z : G)
    (A : I → Finset G) : Prop extends Frame v C rank O p t m k h u g where
  arms : O p = {a,b}
  sub : J ⊂ insert b (O t)
  bj : b ∈ J
  width : 2 ≤ J.card
  before : Pose v O t p m J (O m) B τ
  paid : Early.Guarded v B J
  pure : z ∉ C
  held : B r = {z}
  source : OuterSource v O p B r
  shift : Slide v O p B A r {h,g}

namespace Frame
variable (s : Frame v C rank O p t m k h u g)
include s

theorem both (arms : O p = {a,b}) (pose : Pose v O t p m J (O m) A σ)
    (wa : Whole v A {a,g}) (wb : Whole v A {b,g}) : False := by
  apply s.simultaneous pose
  intro x hx
  rw [arms] at hx
  rcases mem_insert.mp hx with e|e
  · rwa [e]
  rwa [mem_singleton.mp e]

theorem arm_wanted (arms : O p = {a,b}) : Early.Wanted v O {a,g} := by
  by_contra miss
  have wp : Whole v O {a,g} := fun i => le_of_not_gt (fun hi => miss ⟨i,hi⟩)
  obtain ⟨_,_,x,hx,j,_,_,_,bid,_⟩ := s.layout.low_sources
  rw [arms] at hx
  rcases mem_insert.mp hx with e|e
  · exact miss ⟨j,e ▸ bid⟩
  rw [mem_singleton.mp e] at bid
  obtain ⟨A,σ,pose⟩ := s.start (by simp [arms]) bid
  exact s.both arms pose (wp.up pose.rise)
    (s.first_guard (arms.trans (pair_comm _ _)) pose)

theorem supply (arms : O p = {a,b}) :
    ∃ J B τ r z A, Supply v C rank O p t m k h u g a b J B τ r z A := by
  obtain ⟨i,bid⟩ := s.arm_wanted arms
  obtain ⟨V,σ,pre⟩ := s.start (by simp [arms]) bid
  obtain ⟨J,B,τ,aw⟩ := s.force arms pre
  have pb : b ∈ O p := by simp [arms]
  have payA := aw.whole.up aw.rise
  have bj : b ∈ J := by
    obtain ⟨l,_,strict⟩ := aw.claim
    by_contra miss
    have sub : J ⊆ O t := by
      intro y hy
      exact (mem_insert.mp (aw.sub.le hy)).resolve_left (fun e => miss (e ▸ hy))
    exact not_lt_of_ge (((mono_value s.trial.nn l sub).trans (s.tsource l)).trans
      (pre.rise l)) strict
  have notB : ¬ Whole v B {b,g} := s.both arms aw.pose payA
  unfold Whole at notB
  push Not at notB
  obtain ⟨j,want⟩ := notB
  have out : ¬ Home v O p j :=
    fun hi => not_lt_of_ge ((s.arm_paid pb j hi).trans (aw.pose.rise j)) want
  obtain ⟨r,src,path⟩ := aw.pose.clear.source out
  have nt : τ r ≠ t := by
    intro active
    obtain ⟨D,move⟩ := give aw.pose.clear path out want
    obtain ⟨ρ,pose⟩ := aw.pose.shift_left active move
    exact s.both arms pose (payA.up move.better.rise)
      (s.first_guard (arms.trans (pair_comm _ _)) pose)
  have nm : τ r ≠ m := fun e => aw.pose.frozen.out src.1 (e.symm ▸ s.inside)
  obtain ⟨z,zc,old⟩ := aw.pose.aside_mem s.setup.state.paid src.1 nt nm
  have expensive := want.trans_le (major_pair s.trial.nn s.hg (s.highest.best j b (s.pc pb)))
  obtain ⟨A,shift⟩ := give aw.pose.clear path out expensive
  exact ⟨J,B,τ,r,z,A,s,arms,aw.sub,bj,aw.width,aw.pose,(guard_up aw.paid aw.rise),zc,old,src,shift⟩

end Frame
#print axioms Frame.supply
end EFXNPlusFive.CommonHigh
