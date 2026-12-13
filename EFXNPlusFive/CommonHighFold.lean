import EFXNPlusFive.CommonHighRelease

/-! Physical partition of the complementary four-label pool and a single
price squeeze for all branches of [1456] §§2–3. -/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q T J R M : Finset G} {O A B : I → Finset G}
  {h u g a b x y z : G} {p t m k i j : I} {rank : I → ℕ} {σ τ : Equiv.Perm I}

structure Fold (T : Finset G) (b : G) (J R : Finset G) : Prop where
  bt : b ∉ T
  bj : b ∈ J
  dis : Disjoint J R
  cover : J ∪ R = insert b T

def Low (v : I → G → ℝ) (k : I) (h a b g : G) : Prop :=
  value v k {a,b} < v k h ∧ value v k {a,g} < v k h ∧ value v k {b,g} < v k h

namespace Fold
variable (d : Fold T b J R)
include d

omit [Fintype G] in
theorem br : b ∉ R := disjoint_left.mp d.dis d.bj

omit [Fintype G] in
theorem rsub : R ⊆ T := by
  intro y hy
  have mem : y ∈ insert b T := d.cover ▸ mem_union_right J hy
  exact (mem_insert.mp mem).resolve_left (fun e => d.br (e ▸ hy))

omit [Fintype G] in
theorem jsub : J ⊆ insert b T := fun _ hy => d.cover ▸ mem_union_left R hy

omit [Fintype G] in
theorem count : J.card + R.card = T.card + 1 := by
  rw [← card_union_of_disjoint d.dis,d.cover,card_insert_of_notMem d.bt]

omit [Fintype G] in
theorem swap (base : Parts C P (insert b T) M) : Parts C J (P ∪ R) M := by
  refine ⟨?_,?_,fun y hy => base.th y (d.jsub hy),?_⟩
  · intro y
    rw [base.cover,← d.cover,mem_union,mem_union]
    tauto
  · intro y yj yr
    rcases mem_union.mp yr with yp|yr
    · exact base.pt y yp (d.jsub yj)
    exact disjoint_left.mp d.dis yj yr
  intro y hy
  rcases mem_union.mp hy with yp|yr
  · exact base.ph y yp
  exact base.th y (mem_insert_of_mem (d.rsub yr))

omit [Fintype G] in
theorem two (rt : R = {x,y}) (xy : x ≠ y) : Fold T b (insert y J) {x} := by
  have xj : x ∉ J := fun hx => disjoint_left.mp d.dis hx (by simp [rt])
  refine ⟨d.bt,mem_insert_of_mem d.bj,by simp [xy,xj],?_⟩
  rw [← d.cover,rt]
  ext z
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem cheaper (high : v k h ≤ value v k T) (low : value v k J < v k h) :
    v k b < value v k R := by
  have sum : value v k J + value v k R = v k b + value v k T := by
    rw [value,value,← sum_union d.dis,d.cover,sum_insert d.bt,value]
  have inc := add_lt_add_right (low.trans_le high) (v k b)
  have le : v k b + value v k J < value v k R + value v k J := by
    rw [add_comm (value v k R),sum]
    exact inc
  exact lt_of_add_lt_add_right le

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem squeeze (ab : a ≠ b) (bg : b ≠ g) (at' : a ∉ T) (gt : g ∉ T)
    (high : v k h ≤ value v k T) (jl : value v k J < v k h)
    (ag : value v k {a,g} < v k h) (ar : value v k (insert a R) < v k h)
    (gr : value v k (insert g R) < v k h) : Low v k h a b g := by
  have cheap := d.cheaper high jl
  have cost {z : G} (zb : z ≠ b) (zt : z ∉ T) :
      value v k {z,b} < value v k (insert z R) := by
    have zr : z ∉ R := fun hz => zt (d.rsub hz)
    rw [value,value,sum_insert (show z ∉ ({b} : Finset G) by simpa using zb),
      sum_insert zr,sum_singleton]
    exact add_lt_add_right cheap _
  exact ⟨(cost ab at').trans ar,ag,by rw [pair_comm b g];exact (cost bg.symm gt).trans gr⟩

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem squeeze_all (nn : ∀ i z, 0 ≤ v i z) (ab : a ≠ b) (bg : b ≠ g)
    (at' : a ∉ T) (gt : g ∉ T)
    (high : v k h ≤ value v k T) (jl : value v k J < v k h)
    (pool : value v k ({a,g} ∪ R) < v k h) : Low v k h a b g := by
  have price {U : Finset G} (sub : U ⊆ {a,g} ∪ R) : value v k U < v k h :=
    (mono_value nn _ sub).trans_lt pool
  exact d.squeeze ab bg at' gt high jl (price subset_union_left)
    (price (insert_subset (by simp) subset_union_right))
    (price (insert_subset (by simp) subset_union_right))

end Fold

namespace First
variable (s : First v C rank O p t m k h u g a b A σ J B τ)
include s

theorem folded : ∃ R, Fold (O t) b J R ∧ 1 ≤ R.card ∧ R.card ≤ 2 := by
  let R := O t \ J
  have d : Fold (O t) b J R := by
    refine ⟨s.bt,s.bj,disjoint_left.mpr (fun _ hy hy' => (mem_sdiff.mp hy').2 hy),?_⟩
    ext y
    have bj := s.bj
    have ys : y ∈ J → y ∈ insert b (O t) := fun hy => s.award.sub.le hy
    simp only [R,mem_union,mem_sdiff,mem_insert] at *
    by_cases yb : y = b
    · subst y;tauto
    tauto
  have ct := d.count
  have gap := card_lt_card s.award.sub
  rw [card_insert_of_notMem s.bt] at gap
  have := s.award.width
  have := s.triple
  exact ⟨R,d,by omega,by omega⟩

theorem new_parts (d : Fold (O t) b J R) : Parts C J ({a,g} ∪ R) (O m) :=
  d.swap (s.arm_parts s.arms)

theorem new_home : HomeGuard v O p J := by
  have base := s.arm_parts s.arms
  have size : ({a,g} : Finset G).card = 2 := card_pair s.ac
  have patch := base.into size.ge s.award.width s.setup.two.ge s.award.sub.le
  intro i hi
  rw [← s.pre.home i hi]
  exact s.pre.forbid_home_current s.setup.state.toSelected patch
    (s.setup.guard_pair patch.left.2 size s.pre.rise) s.award.paid (s.setup.guard_m s.pre.rise) i hi

theorem paid_j : Early.Guarded v B J := guard_up s.award.paid s.award.rise

theorem paid_a : Whole v B {a,g} := s.award.whole.up s.award.rise

theorem guarded_end (d : Fold (O t) b J R)
    (guard : Early.Guarded v B ({a,g} ∪ R)) : Low v k h a b g := by
  let i := σ.symm t
  have held : A i = {a,g} := s.pre.left (σ.apply_symm_apply _)
  have inc : value v i (A i) ≤ value v i ({a,g} ∪ R) :=
    mono_value s.trial.nn i (by rw [held];exact subset_union_left)
  have high := ((s.setup.cap i).trans (s.pre.rise i)).trans inc
  obtain ⟨jl,pl⟩ := s.setup.full_low s.award.pose (s.new_parts d) s.paid_j guard
    ⟨i,high,fun y hy => (s.award.paid i y hy).trans inc⟩ (.inr ⟨A,s.award.prior⟩) k s.path
  exact d.squeeze_all s.trial.nn s.ab s.bc s.at' s.gt s.high jl pl

end First
#print axioms First.guarded_end
end EFXNPlusFive.CommonHigh
