import EFXNPlusFive.CommonConeCross

/-! Retained M, a real mixed complaint on its side, and paid g-arms.
A genuine competing alternate already implies both the strict
individual cap and the joint economic cut in the original cone. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem Parts.total (L : Parts C P Q H) (v : I → G → ℝ) (i : I) :
    value v i P + value v i Q + value v i H = value v i C := by
  have pq : Disjoint P Q := disjoint_left.mpr L.pt
  have ph : Disjoint (P ∪ Q) H := disjoint_left.mpr (by
    intro x hx
    exact (mem_union.mp hx).elim (L.ph x) (L.th x))
  have eq : C = P ∪ Q ∪ H := by
    ext x
    rw [L.cover,mem_union,mem_union,or_assoc]
  unfold value
  rw [eq,sum_union ph,sum_union pq]

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem Parts.exchange (L : Parts C P Q H) (R : Parts C E J H) (v : I → G → ℝ) (i : I) :
    value v i P + value v i Q = value v i E + value v i J :=
  add_right_cancel ((L.total v i).trans (R.total v i).symm)

namespace InsideGate
variable (S : InsideGate v C rank O p t m h u g)
include S

theorem base : Parts C (insert g (O p)) (O t) (O m) := by
  have r : Parts (insert g (O m)) {g} ∅ (O m) := by
    refine ⟨fun y => by simp,fun y _ => notMem_empty _,?_,fun y hy => (notMem_empty y hy).elim⟩
    intro y hy
    rw [mem_singleton.mp hy]
    exact S.toTwoLow.spare.free m
  simpa using parts_of_old S.paid S.toTwoLow.spare r

theorem full (hz : z ∈ O t) (D : Pose v O p t m (Alt O t g z) (O m) A σ)
    (guard : Early.Guarded v A (insert z (O p))) :
    ∀ k, Home v O t k → value v k (Alt O t g z) < v k h ∧
      value v k (insert z (O p)) < v k h := by
  have up := mono_value S.trial.nn p (subset_insert z (O p))
  exact S.setup.full_low D (S.parts hz) (guard_up (S.alt_heads hz) D.rise) guard
    ⟨p,(S.setup.cap p).trans up,Heads.raise (S.alt_heads hz p) up⟩ (.inl (S.alt_heads hz))

theorem crossed_low (hz : z ∈ O t) (pp : O p = {a,b}) (ab : a ≠ b)
    (want : Wants v O t {a,g}) (D : Pose v O p t m (Alt O t g z) (O m) A σ)
    (E : Pose v O p t m {a,z} (O m) B τ) (tk : Home v O t k) :
    value v k (Alt O t g z) < v k h ∧
    value v k (Alt O t g z) + value v k (insert z (O p)) < v k h + v k h := by
  have ha : a ∈ O p := by rw [pp];simp
  have hb : b ∈ O p := by rw [pp];simp
  have guard := S.pair_guarded (S.pc ha) (S.tc hz)
  have pc := card_pair (S.distinct_pt ha hz)
  have parts := S.side_parts hz pp ab
  have seen := S.seed D (subset_insert b (Alt O t g z))
  obtain ⟨U,V,split,low⟩ := S.pair_plain_low S.inside S.mixed E parts pc seen
  have cut : value v k (Alt O t g z) + value v k (insert z (O p)) < v k h + v k h := by
    rw [(S.parts hz).exchange split]
    exact add_lt_add (low k tk).1 (low k tk).2
  refine ⟨?_,cut⟩
  rcases S.active_only S.inside S.mixed E parts pc.ge (guard_up guard E.rise) (.inl guard)
      with stop|⟨_,_,s,_,_,_,_,_,_,src,_,slot⟩
  · obtain ⟨j,_,up⟩ := seen
    have high := (S.setup.cap j).trans up
    have end' := S.setup.full_low E parts (guard_up guard E.rise) stop
      ⟨j,high,Heads.raise (S.at_high (S.pc ha) (S.tc hz) j) high⟩ (.inl guard)
    exact lt_of_le_of_lt (mono_value S.trial.nn k (subset_insert b _)) (end' k tk).2
  have arm := (S.t_arm hz ha D).source E.home src (E.left slot)
  have pay := S.arm_pay pp E.rise arm (S.opposite_arm hz ha hb ab want D)
  apply lt_of_not_ge
  intro high
  have small : value v k (insert z (O p)) < v k h := by
    exact lt_of_not_ge (fun ge => cut.not_ge (add_le_add high ge))
  have sub : ({a,z} : Finset G) ⊆ insert z (O p) :=
    insert_subset (mem_insert_of_mem ha) (singleton_subset_iff.mpr (mem_insert_self _ _))
  exact E.home_chair S.setup (S.parts hz).swap sub pay (guard_up (S.alt_heads hz) E.rise)
    tk high (heads_of_ge S.trial.nn (small.le.trans high))

theorem low (hz : z ∈ O t) (D : Pose v O p t m (Alt O t g z) (O m) A σ)
    (tk : Home v O t k) :
    value v k (Alt O t g z) < v k h ∧
    value v k (Alt O t g z) + value v k (insert z (O p)) < v k h + v k h := by
  by_cases good : Early.Guarded v A (insert z (O p))
  · obtain ⟨x,y⟩ := S.full hz D good k tk
    exact ⟨x,add_lt_add x y⟩
  obtain ⟨a,b,pp,ab,want⟩ := S.arms
  obtain ⟨B,τ,E,_⟩ := S.cross_arm hz pp ab want D good
  exact S.crossed_low hz pp ab want D E tk

theorem economy (tk : Home v O t k) :
    value v k (insert g (O p)) + value v k (O t) < v k h + v k h := by
  obtain ⟨z,hz,i,bid⟩ := S.toTwoLow.alternate_buyer
  obtain ⟨A,σ,D⟩ := S.place hz bid
  rw [S.base.exchange (S.parts hz)]
  exact (S.low hz D tk).2

end InsideGate
#print axioms InsideGate.low
#print axioms InsideGate.economy
end
end EFXNPlusFive.CommonTopMenu
