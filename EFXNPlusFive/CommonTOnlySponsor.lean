import EFXNPlusFive.CommonTOnlyLowTrial
import EFXNPlusFive.CommonTOnlyHead

/-! Any actual private label on the exterior a-arm is worth more at m
than both the high pair and the original whole triple. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G}
  {p t m i j r : I} {rank : I → ℕ} {h u g z a b : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem exterior_sponsor (hm : Home v O t m) (off : ¬ Home v O t i)
    (rr : r ∉ ({p,t,m} : Finset I)) (zc : z ∉ C) (zr : O r = {z})
    (ri : Home v O r i) (first : Arc v O p r) (quiet : ∀ l, l ≠ p → v l z ≤ value v l (O l))
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (jz : TOnly v O p t m j) (iBid : value v i (O i) < value v i {a,u})
    (jBid : value v j (O j) < value v j {a,g}) :
    value v m (O t) < v m z ∧ value v m {h,g} < v m z := by
  classical
  obtain ⟨J,sub,bJ,lo,hi,guard,k,kz,kBid⟩ := s.t_only_head ha hb ab off iBid jz jBid
  have existsF : ∃ f ∈ O t, f ∉ J := by
    by_contra! all
    have eq : J = insert b (O t) := Subset.antisymm sub (insert_subset bJ all)
    have bt : b ∉ O t := fun owns => (distinct s.paid).1 (s.paid.unique _ _ b hb owns)
    rw [eq,card_insert_of_notMem bt,s.triple] at hi
    omega
  obtain ⟨f,fT,fJ⟩ := existsF
  have fH := (s.exterior_parts ha hb ab).th f (mem_insert_of_mem fT)
  have ac := (s.paid.active p (by simp)).2 ha
  have jHigh := jBid.le.trans (major_pair s.trial.nn s.hg (s.highest.best j a ac))
  have Jlow : value v m J < max (v m h) (v m z) := by
    apply lt_of_not_ge
    intro bill
    exact s.exterior_low_trial hm off rr zc zr ri first quiet ha hb ab jz iBid.le jHigh
      sub lo hi fT fJ fH (.inr ⟨rfl,rfl⟩) guard ((le_max_left ..).trans bill)
      ((le_max_right ..).trans bill) (self_heads s.trial.nn _ _)
  have hHigh := atom_le s.trial.nn m (mem_insert_self h ({g} : Finset G))
  have high : value v m {h,g} < v m z := by
    apply lt_of_not_ge
    intro cost
    have old := Jlow.le.trans (max_le hHigh cost)
    exact s.exterior_low_trial hm off rr zc zr ri first quiet ha hb ab kz iBid.le kBid.le
      sub lo hi fT fJ fH (.inl ⟨rfl,rfl⟩) guard hHigh cost
      (Heads.raise (self_heads s.trial.nn m J) old)
  have Tlow := s.exterior_triple_below_sponsor hm off rr zc zr ri first quiet ha hb ab jz iBid jBid
  exact ⟨Tlow.trans_le (max_le (hHigh.trans high.le) le_rfl),high⟩

end TwoLow
#print axioms TwoLow.exterior_sponsor
end EFXNPlusFive.CommonTopMenu
