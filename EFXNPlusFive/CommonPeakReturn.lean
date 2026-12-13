import EFXNPlusFive.CommonPeakPairs
import EFXNPlusFive.CommonHighReturn
import EFXNPlusFive.CommonOutsideUnpaid

/-! [1481] §2. With genuine mixed support, any high T pair would
supply the reverse price test directly, with no g+x dispute. -/
namespace EFXNPlusFive
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach CommonHigh
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P S : Finset G} {O : I → Finset G}
  {h u g a b x z : G} {p t m k : I} {rank : I → ℕ} {μ : Equiv.Perm I}

namespace CommonTopMenu.TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem every_t_pair (inside : Home v O p m)
    (arms : O p = {a,b}) (mixed : Mixing v O p m a u μ)
    (path : Home v O p k) (sub : S ⊆ O t) (sc : S.card = 2) :
    value v k S < v k h := by
  apply lt_of_not_ge
  intro high
  have parts := s.base_parts
  have dis : Disjoint S (O m) := (disjoint_left.mpr parts.ph).mono_left sub
  have sep : Disjoint S (insert g (O p)) := (disjoint_left.mpr parts.pt).mono_left sub
  have low {Q : Finset G} (qs : Q ⊆ insert g (O p)) (qc : Q.card = 2) :
      value v k Q < v k h := by
    apply lt_of_not_ge
    exact s.not_two_high inside path sc (sub.trans parts.swap.core_middle) dis qc
      (qs.trans parts.core_middle) ((disjoint_left.mpr parts.th).mono_left qs)
      (sep.mono_right qs) high
  have frame : Frame v C rank O p t m k h u g := by
    refine ⟨s,inside,path,high.trans (mono_value s.trial.nn _ sub),
      .inr ⟨low (subset_insert _ _) s.pair,?_⟩⟩
    intro y hy
    have yg : y ≠ g := fun e => s.spare.free p (e ▸ hy)
    exact low (insert_subset (mem_insert_of_mem hy) (singleton_subset_iff.mpr (mem_insert_self _ _)))
      (card_pair yg)
  exact frame.impossible arms mixed

end CommonTopMenu.TwoLow

namespace CommonOutside.Remount
variable (s : Remount v C rank O p t m h u g a b μ)
include s

theorem mix : Mixing v O p m a u μ := by
  refine ⟨?_,s.chosen.gain⟩
  intro i hi
  apply s.chosen.fixed
  intro side
  exact hi.elim side.not_m (fun no => no (s.path side))

theorem cheap_pair (path : Home v O p k) (sub : S ⊆ O t) (sc : S.card = 2) :
    value v k S < v k h :=
  s.every_t_pair s.reaches_m s.arms s.mix path sub sc

theorem cheap_alt (path : Home v O p k) (hx : x ∈ O t) :
    value v k (alt (O t) x g) < value v k {h,g} := by
  have low := s.cheap_pair path (erase_subset x (O t))
    (by rw [card_erase_of_mem hx,s.triple])
  have ng : g ∉ (O t).erase x := fun h' => s.spare.free _ (mem_erase.mp h').2
  rw [pair_comm h g]
  simp only [alt,value,sum_insert ng,sum_insert (show g ∉ ({h} : Finset G) by
    simpa using s.hg.symm),sum_singleton]
  exact add_lt_add_right low _

end CommonOutside.Remount
#print axioms CommonTopMenu.TwoLow.every_t_pair
#print axioms CommonOutside.Remount.cheap_alt
end EFXNPlusFive
