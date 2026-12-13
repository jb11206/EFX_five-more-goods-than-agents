import EFXNPlusFive.CommonHighRequest
import EFXNPlusFive.CommonDual
import EFXNPlusFive.CommonTopBridge

/-! [1456] reversed orientation. M belongs to the p cone; no assumption
about m versus the t cone is made. Both low arms are physical labels. -/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
open EFXNPlusFive.Quartet (Walk)
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q T J : Finset G} {O A B : I → Finset G}
  {h u g a b x y z : G} {p t m k i j : I} {rank : I → ℕ} {σ τ : Equiv.Perm I}

structure Frame (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m k : I) (h u g : G) : Prop
    extends TwoLow v C rank O p t m h u g where
  inside : Home v O p m
  path : Home v O p k
  high : v k h ≤ value v k (O t)
  /-- Either the original dispute used in [1456], or the independent
  no-two-high-pairs bound of [1481] at this particular k. -/
  basis : (∃ x ∈ O t, ∃ j, value v j (O j) < value v j {x,g}) ∨
    (value v k (O p) < v k h ∧ ∀ a ∈ O p, value v k {a,g} < v k h)

namespace Frame
variable (s : Frame v C rank O p t m k h u g)
include s

theorem setup : Setup v C rank O t p m h := by
  refine ⟨?_,s.highest,s.inside,by rw [s.topPair,card_pair s.hu]⟩
  rw [show ({t,p,m} : Finset I) = {p,t,m} by ext; simp [or_left_comm]]
  exact s.trial

theorem roots (i : I) : Home v O p i ∨ Home v O t i := by
  rcases s.origins i with pi|ti|mi
  · exact .inl pi
  · exact .inr ti
  exact .inl (s.inside.trans mi)

theorem pc (ha : a ∈ O p) : a ∈ C := (s.paid.active p (by simp)).2 ha
theorem tc (hx : x ∈ O t) : x ∈ C := (s.paid.active t (by simp)).2 hx
theorem off (ha : a ∈ O p) : a ∉ O t :=
  fun ht => (distinct s.paid).1 (s.paid.unique _ _ _ ha ht)
theorem ag (ha : a ∈ O p) : a ≠ g := fun e => s.spare.free p (e ▸ ha)
theorem xg (hx : x ∈ O t) : x ≠ g := fun e => s.spare.free t (e ▸ hx)

theorem parts : Parts C (insert g (O p)) (O t) (O m) := by
  have r : Parts (insert g (O m)) {g} ∅ (O m) := by
    refine ⟨fun y => by simp,fun y _ => notMem_empty _,?_,fun y hy => (notMem_empty y hy).elim⟩
    intro y hy
    rw [mem_singleton.mp hy]
    exact s.spare.free m
  simpa using parts_of_old s.paid s.spare r

theorem neq (arms : O p = {a,b}) : a ≠ b := by
  intro e
  have len := s.pair
  rw [arms,e,insert_eq_of_mem (mem_singleton_self b),card_singleton] at len
  contradiction

theorem arm_parts (arms : O p = {a,b}) : Parts C {a,g} (insert b (O t)) (O m) := by
  have r := s.parts.swap
  have bg := s.ag (show b ∈ O p by simp [arms])
  rw [arms,show ({g,a,b} : Finset G) = {b,a,g} by ext; simp; tauto] at r
  exact r.back (by simp [bg,(s.neq arms).symm])

theorem arm_paid (ha : a ∈ O p) : HomeGuard v O p {a,g} :=
  fun _ path => s.trial.no_local (by simp) s.spare.mem s.spare.free
    (insert_subset (mem_insert_of_mem ha) (singleton_subset_iff.mpr (mem_insert_self _ _)))
    (card_pair (s.ag ha)).ge (s.pair_guarded (s.pc ha) s.spare.mem) path

theorem start (ha : a ∈ O p) (want : value v i (O i) < value v i {a,g}) :
    ∃ A σ, Pose v O t p m {a,g} (O m) A σ := by
  have out : ¬ Home v O p i := fun hi => (s.arm_paid ha i hi).not_gt want
  have path := (s.roots i).resolve_left out
  obtain ⟨A,step⟩ := give (settled_start s.trial.clear p) (old_path path out) out want
  have base : Pose v O t p m (O t) (O m) O (Equiv.refl I) := by
    refine ⟨?_,fun _ _ => rfl,fun _ _ => rfl,fun _ => Or.inl rfl,settled_start s.trial.clear p⟩
    funext i
    change O i = board O t p m (O t) (O p) (O m) i
    unfold board
    split_ifs with e e' e'' <;> simp_all only
  exact ⟨A,base.shift_left (s:=t) rfl step⟩

theorem force (arms : O p = {a,b}) (pose : Pose v O t p m {a,g} (O m) A σ) :
    ∃ J B τ, Award v C O t p m h {a,g} (insert b (O t)) A J B τ := by
  have ha : a ∈ O p := by simp [arms]
  have hb : b ∈ O p := by simp [arms]
  have sub : O t ⊂ insert b (O t) :=
    ⟨subset_insert _ _,fun back => s.off hb (back (mem_insert_self _ _))⟩
  exact s.setup.high_request pose (s.arm_parts arms) (card_pair (s.ag ha)) (s.arm_paid ha)
    sub (by rw [s.triple];decide) (guard_up (fun i => s.paid.efx i t) pose.rise)
    s.path s.high

theorem first_guard (arms : O p = {a,b}) (pose : Pose v O t p m {a,g} (O m) A σ) :
    Whole v A {a,g} := by
  obtain ⟨_,_,_,a⟩ := s.force arms pose
  exact a.whole

end Frame
#print axioms Frame.force
end EFXNPlusFive.CommonHigh
