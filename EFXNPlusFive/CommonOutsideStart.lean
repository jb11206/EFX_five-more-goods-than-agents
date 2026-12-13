import EFXNPlusFive.CommonOutsideBank
import EFXNPlusFive.CommonDual

/-!
# Original-price separation and the complete [1462] entrance

The mixed arm actually seated by the remount need not coincide with
the arm at the original failed g offer. Keep the two choices distinct.
The crossed path comparisons recut both donor packets simultaneously.
-/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk)
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {B : I → Finset G}
  {rank : I → ℕ} {h u g c e x a b w : G} {p t m i j : I} {σ : Equiv.Perm I}

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem swap_price (xw : x ≠ w) (aw : a ≠ w) (le : v i x ≤ v i a) :
    value v i {x,w} ≤ value v i {a,w} := by
  simp only [value,sum_insert (show x ∉ ({w} : Finset G) by simpa using xw),
    sum_insert (show a ∉ ({w} : Finset G) by simpa using aw),sum_singleton]
  exact add_le_add_left le _

namespace Outside
variable (s : Outside v C rank B p t m h u g)
include s

/-- Original buyer supplied by the t-only path, with both arms named. -/
theorem arms_offer :
    ∃ a b j, B p = {a,b} ∧ a ≠ b ∧ Walk (Arc v B) t j ∧
      value v j (B j) < value v j {a,g} := by
  obtain ⟨_,_,a,ha,j,path,_,_,want,_⟩ := s.layout.low_sources
  obtain ⟨b,hb⟩ := card_eq_one.mp (show ((B p).erase a).card = 1 by
    rw [card_erase_of_mem ha,s.pair])
  exact ⟨a,b,j,by rw [← hb,insert_erase ha],
    fun e => notMem_erase a (B p) (by rw [hb]; exact mem_singleton.mpr e),path,want⟩

theorem crossed_arm (arms : B p = {a,b}) (ab : a ≠ b)
    (tj : Walk (Arc v B) t j) (want : value v j (B j) < value v j {a,g})
    (hx : x ∈ B t) (pi : Walk (Arc v B) p i) (nt : ¬ Walk (Arc v B) t i) :
    value v i {b,x} ≤ value v i (B i) := by
  apply le_of_not_gt
  intro bid
  have xg : x ≠ g := fun eq => s.spare.free t (eq ▸ hx)
  exact s.trial.no_crossed_arms (by simp) (by simp) (CommonTopMenu.distinct s.paid).1
    (by rw [arms];simp) (by rw [arms];simp) ab.symm hx s.spare.mem (.inr s.spare.free) xg
    pi tj nt bid want.le

/-- The low-pair holder cannot be any original buyer of g plus a T arm.
Weak singleton comparison suffices, so the statement also covers ties. -/
theorem root_g (hx : x ∈ B t) : value v p {x,g} ≤ value v p (B p) := by
  obtain ⟨a,b,j,arms,ab,path,bid⟩ := s.arms_offer
  have lower := s.crossed_arm arms ab path bid hx .refl s.root.1
  have hp : b ∈ B p := by rw [arms]; simp
  have gx : g ≠ x := fun eq => s.spare.free t (eq.symm ▸ hx)
  have bx : b ≠ x := fun eq =>
    (CommonTopMenu.distinct s.paid).1 (s.paid.unique p t x (eq ▸ hp) hx)
  rw [pair_comm x g]
  exact (swap_price gx bx (s.spare_at_pair (by simp) s.pair hp)).trans lower

theorem disputed_location (hx : x ∈ B t) (bid : value v i (B i) < value v i {x,g}) :
    Side v B t m i ∧ i ≠ p ∧ value v i (B i) < value v i {h,g} := by
  obtain ⟨_,nt,nm,high⟩ := s.pair_location hx bid
  refine ⟨⟨nt,nm⟩,?_,high⟩
  intro hp
  subst i
  exact not_lt_of_ge (s.root_g hx) bid

end Outside

namespace Remount
variable (s : Remount v C rank B p t m h u g c e σ)
include s

/-- The winning mixed arm beats its actual opposite at m: otherwise
the simultaneous p path and a stationary m comparison restore a paid
three-packet improvement. -/
theorem arm_price : v m e < v m u := by
  apply lt_of_not_ge
  intro low
  obtain ⟨k,hk,_,want⟩ := s.old_dispute
  have take : value v m (B m) ≤ value v m {e,h} := by
    rw [s.topPair,pair_comm h u]
    exact swap_price s.hu.symm (s.off_top s.other).symm low
  exact s.trial.no_crossed_arms (by simp) (by simp) (CommonTopMenu.distinct s.paid).2.1
    s.carried s.other s.distinctArms s.at_u s.highest.label (.inl s.at_m) s.hu.symm
    (s.path hk) .refl hk.2 want take

theorem reaches_outside (nt : ¬ Walk (Arc v B) t i) : Walk (Arc v B) p i := by
  rcases s.origins i with pi|ti|mi
  · exact pi
  · exact (nt ti).elim
  exact s.reaches_m.trans mi

theorem opposite_all (arms : B p = {a,b}) (ab : a ≠ b)
    (tj : Walk (Arc v B) t j) (want : value v j (B j) < value v j {a,g})
    (hx : x ∈ B t) (nt : ¬ Walk (Arc v B) t i) : value v i {b,x} ≤ value v i (B i) :=
  s.crossed_arm arms ab tj want hx (s.reaches_outside nt) nt

/-- On the whole exterior of the t cone, not only the optimised side,
the remount buys h+g. The rest are on an original m path. -/
theorem exterior_high (nt : ¬ Walk (Arc v B) t i) :
    value v i {h,g} ≤ value v i (hold B p c u σ i) := by
  by_cases mi : Walk (Arc v B) m i
  · exact (s.shut_m i mi).trans (s.chosen.gain i)
  exact s.high_pad ⟨nt,mi⟩

end Remount

/-- An explicit first bare receipt in the *same* winning placement,
whenever some original g+x pair was strictly wanted. -/
structure Private (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (B : I → Finset G) (p t m : I) (h u g c e : G) (σ : Equiv.Perm I)
    (w : G) : Prop extends Remount v C rank B p t m h u g c e σ where
  outside : w ∉ C
  seatedFirst : hold B p c u σ p = {w}
  oldFirst : B (σ p) = {w}
  nontrivial : σ p ≠ p
  raised : value v p (B p) < v p w
  protectedRow : ∀ l, l ≠ p → v l w ≤ value v l (B l)
  aboveT : value v m (B t) < v m w
  aboveG : value v m {h,g} < v m w
  aboveE : value v m {h,e} < v m w

theorem Remount.private_of_dispute (s : Remount v C rank B p t m h u g c e σ)
    (hx : x ∈ B t) (bid : value v i (B i) < value v i {x,g}) :
    ∃ w, Private v C rank B p t m h u g c e σ w := by
  obtain ⟨hi,ip,want⟩ := s.disputed_location hx bid
  obtain ⟨w,wc,seat,old,move,high,guard,t',g',e'⟩ := s.first hi ip want
  exact ⟨w,s,wc,seat,old,move,high,guard,t',g',e'⟩

/-- No original mixed dispute need be given in this branch: otherwise
[908] would already have guarded every g+x pair. -/
theorem Outside.unpaid_start (s : Outside v C rank B p t m h u g)
    (hx : x ∈ B t) (bid : value v i (B i) < value v i {x,g}) :
    ∃ c e σ w, Private v C rank B p t m h u g c e σ w := by
  by_cases mixed : ∀ l a, a ∈ B p → value v l {a,u} ≤ value v l (B l)
  · exact (not_lt_of_ge ((s.first_cut mixed).2.2 i x hx) bid).elim
  push Not at mixed
  obtain ⟨j,a,ha,jbid⟩ := mixed
  obtain ⟨c,e,σ,start⟩ := s.select ha jbid
  obtain ⟨w,win⟩ := start.private_of_dispute hx bid
  exact ⟨c,e,σ,w,win⟩

#print axioms Remount.arm_price
#print axioms Outside.unpaid_start
end EFXNPlusFive.CommonOutside
