import EFXNPlusFive.CommonRetainedBare
import EFXNPlusFive.CommonTopPool

/-! Every proper admissible request on an eight-label core leaves an
actual pad. A second spare is possible only in the all-pairs shape. -/
namespace EFXNPlusFive.CommonReach
open Finset CommonTopMenu CommonTopRepair CommonJoint
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q T M : Finset G} {O A : I → Finset G}
  {h x z : G} {p d m s : I} {rank : I → ℕ} {σ : Equiv.Perm I}

omit [Fintype G] in
theorem parts_size (parts : Parts C P T M) :
    P.card + T.card + M.card = C.card := by
  have pt : Disjoint P T := disjoint_left.mpr parts.pt
  have ph : Disjoint (P ∪ T) M := disjoint_left.mpr (by
    intro y hy
    exact (mem_union.mp hy).elim (parts.ph y) (parts.th y))
  have eq : C = P ∪ T ∪ M := by
    ext y
    rw [parts.cover,mem_union,mem_union,or_assoc]
  rw [eq,card_union_of_disjoint ph,card_union_of_disjoint pt]

omit [Fintype G] in
theorem stock_of_parts (parts : Parts C P T M) (eight : C.card = 8)
    (pc : 2 ≤ P.card) (mc : 2 ≤ M.card) (sub : Q ⊂ T) (qc : 2 ≤ Q.card)
    (xt : x ∈ T) (xq : x ∉ Q) : Stock C P Q M x := by
  have nx : x ∉ P := fun yes => parts.pt x yes xt
  refine ⟨parts.into pc qc mc sub.le,parts.core_middle xt,nx,xq,parts.th x xt,?_⟩
  have sz := parts_size parts
  have diff := card_lt_card sub
  by_cases all : (insert x Q) = T
  · right
    rwa [all]
  left
  have lt := card_lt_card (ssubset_iff_of_subset (insert_subset xt sub.le) |>.mpr
    (by
      by_contra! h'
      apply all
      refine Subset.antisymm (insert_subset xt sub.le) ?_
      exact fun y hy => h' y hy))
  rw [card_insert_of_notMem xq] at lt
  omega

namespace Setup
variable (a : Setup v C rank O p d m h)
include a

theorem eight : C.card = 8 := by
  let S : Finset I := {p,d,m}
  have u : PaidThree v C S O := a.state.paid
  have out : (univ \ S).biUnion O = univ \ C := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hy
      exact mem_sdiff.mpr ⟨mem_univ _,fun yc => (mem_sdiff.mp hi).2
        (((deck u).where_active _ mem).mp yc)⟩
    intro hy
    obtain ⟨i,hi⟩ := u.outside y (mem_sdiff.mp hy).2
    exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,fun yes => (mem_sdiff.mp hy).2
      ((u.active _ yes).2 hi)⟩,hi⟩
  have card (i : I) (hi : i ∈ univ \ S) : (O i).card = 1 := by
    obtain ⟨z,_,e⟩ := u.bare i (mem_sdiff.mp hi).2
    rw [e,card_singleton]
  have outside : (univ \ C).card + 3 = Fintype.card I := by
    rw [← out,card_biUnion (by
      intro i _ j _ ne
      exact disjoint_left.mpr (fun y hi hj => ne (u.unique i j y hi hj))),
      sum_eq_card_nsmul card]
    simpa [u.three] using card_sdiff_add_card_eq_card (subset_univ S)
  have count := card_sdiff_add_card_eq_card (subset_univ C)
  rw [card_univ,a.state.hex] at count
  omega

theorem stock (parts : Parts C P T (O m)) (pc : 2 ≤ P.card)
    (sub : Q ⊂ T) (qc : 2 ≤ Q.card) (xt : x ∈ T) (xq : x ∉ Q) :
    Stock C P Q (O m) x :=
  stock_of_parts parts a.eight pc a.two.ge sub qc xt xq

theorem choose_stock (parts : Parts C P T (O m)) (pc : 2 ≤ P.card)
    (sub : Q ⊂ T) (qc : 2 ≤ Q.card) : ∃ x ∈ T, Stock C P Q (O m) x := by
  obtain ⟨x,xt,xq⟩ := not_subset.mp sub.2
  exact ⟨x,xt,a.stock parts pc sub qc xt xq⟩

theorem guard_pair (sub : P ⊆ C) (card : P.card = 2) (rise : Rise v O A) :
    Early.Guarded v A P :=
  fun i g hg => (a.pair_heads_at sub card i g hg).trans ((a.cap i).trans (rise i))

theorem guard_m (rise : Rise v O A) : Early.Guarded v A (O m) :=
  fun i g hg => (a.M_heads i g hg).trans ((a.cap i).trans (rise i))

end Setup
#print axioms Setup.choose_stock
end EFXNPlusFive.CommonReach
