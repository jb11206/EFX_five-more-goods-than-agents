import EFXNPlusFive.CommonClash

/-!
# Whole-price bounds on remaining original labels [1456] §2

This argument treats both the priced and underpriced old heads of J.
It never uses the head payments at the shifted prices as old payments.
-/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q T J R : Finset G} {O A B : I → Finset G}
  {h u g a b x y z : G} {p t m k i j : I} {rank : I → ℕ} {σ τ : Equiv.Perm I}

structure First (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m k : I) (h u g a b : G)
    (A : I → Finset G) (σ : Equiv.Perm I) (J : Finset G)
    (B : I → Finset G) (τ : Equiv.Perm I) : Prop
    extends Frame v C rank O p t m k h u g where
  arms : O p = {a,b}
  strictA : Early.Wanted v O {a,g}
  conflict : ∃ x ∈ O t, ∃ j, value v j (O j) < value v j {x,g}
  pre : Pose v O t p m {a,g} (O m) A σ
  award : Award v C O t p m h {a,g} (insert b (O t)) A J B τ

namespace First
variable (s : First v C rank O p t m k h u g a b A σ J B τ)
include s

theorem pa : a ∈ O p := by simp [s.arms]
theorem pb : b ∈ O p := by simp [s.arms]
theorem ab : a ≠ b := s.neq s.arms
theorem ac : a ≠ g := s.ag s.pa
theorem bc : b ≠ g := s.ag s.pb
theorem bt : b ∉ O t := s.off s.pb
theorem at' : a ∉ O t := s.off s.pa
theorem gt : g ∉ O t := s.spare.free t
theorem jc : J ⊆ C := s.award.sub.le.trans (s.arm_parts s.arms).core_middle
theorem aj : a ∉ J := fun y => (s.arm_parts s.arms).pt a (by simp) (s.award.sub.le y)
theorem gj : g ∉ J := fun y => (s.arm_parts s.arms).pt g (by simp) (s.award.sub.le y)

theorem new_strict : Early.Wanted v O J := by
  obtain ⟨i,_,hi⟩ := s.award.claim
  exact ⟨i,(s.pre.rise i).trans_lt hi⟩

theorem bj : b ∈ J := by
  obtain ⟨i,bid⟩ := s.new_strict
  by_contra miss
  have sub : J ⊆ O t := by
    intro r hr
    exact (mem_insert.mp (s.award.sub.le hr)).resolve_left (fun e => miss (e ▸ hr))
  exact not_lt_of_ge ((mono_value s.trial.nn i sub).trans (s.tsource i)) bid

theorem anchor :
    ∃ L ⊆ J, ∃ r, Demand v O p t g L r ∧ ¬ Home v O p r := by
  have js : Local O p t g J := by
    intro y hy
    rcases mem_insert.mp (s.award.sub.le hy) with e|yt
    · exact .inl (e.symm ▸ s.pb)
    exact .inr (.inl yt)
  obtain ⟨L,lj,r,d⟩ := s.original_demand js s.new_strict
  obtain ⟨i,bid⟩ := s.strictA
  obtain ⟨arm,off⟩ := s.arm_demand s.pa bid
  refine ⟨L,lj,r,d,s.exclusive_t arm off d ?_⟩
  exact disjoint_left.mpr (fun {y} hy hc => (s.arm_parts s.arms).pt y hc (s.award.sub.le (lj hy)))

theorem conflict_in (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g}) :
    x ∈ J := by
  obtain ⟨L,lj,r,d,off⟩ := s.anchor
  obtain ⟨left,out⟩ := s.conflict_demand hx bid
  by_contra miss
  apply s.exclusive_t d off left _ ((s.roots i).resolve_right out)
  apply disjoint_left.mpr
  intro y hy yl
  rcases mem_insert.mp hy with e|e
  · exact miss (e ▸ lj yl)
  exact s.gj ((mem_singleton.mp e) ▸ lj yl)

theorem release (rt : R ⊆ O t) (dis : Disjoint J R) :
    Whole v O (insert a R) ∧ Whole v O (insert b R) ∧ Whole v O (insert g R) := by
  obtain ⟨L,lj,r,d,off⟩ := s.anchor
  obtain ⟨j,want⟩ := s.strictA
  obtain ⟨arm,armOut⟩ := s.arm_demand s.pa want
  obtain ⟨x,hx,i,bid⟩ := s.conflict
  obtain ⟨left,out⟩ := s.conflict_demand hx bid
  have xr : x ∉ R := disjoint_left.mp dis (s.conflict_in hx bid)
  have gr : g ∉ R := fun h' => s.gt (rt h')
  have site {c : G} (cp : c ∈ O p) : Local O p t g (insert c R) := by
    intro y hy
    rcases mem_insert.mp hy with e|yr
    · exact .inl (e.symm ▸ cp)
    exact .inr (.inl (rt yr))
  have away {c : G} (cp : c ∈ O p) : Disjoint ({x,g} : Finset G) (insert c R) := by
    have cx : c ≠ x := fun e => s.off cp (e.symm ▸ hx)
    simp [disjoint_insert_left,xr,gr,cx,s.ag cp]
  have notL {c : G} (nc : c ∉ J) : Disjoint L (insert c R) := by
    apply disjoint_left.mpr
    intro y yl hy
    rcases mem_insert.mp hy with e|yr
    · exact nc (e ▸ lj yl)
    exact disjoint_left.mp dis (lj yl) yr
  refine ⟨s.paid_between left out d off (site s.pa) (away s.pa) (notL s.aj),
    s.paid_between left out arm armOut (site s.pb) (away s.pb) ?_,
    s.paid_spare d off (insert_subset_insert g rt) (notL s.gj)⟩
  have ar : a ∉ R := fun h' => s.at' (rt h')
  simp [disjoint_insert_left,ar,gr,s.ab.symm,s.bc]

end First
#print axioms First.release
end EFXNPlusFive.CommonHigh
