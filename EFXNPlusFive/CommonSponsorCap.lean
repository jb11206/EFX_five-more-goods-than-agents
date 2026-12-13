import EFXNPlusFive.CommonInnerGExit
import EFXNPlusFive.CommonPlainSponsor

/-! The common ceiling for each actual sponsor, in its original restricted run. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G}
  {p t m : I} {rank : I → ℕ} {h u g : G}

theorem TwoLow.sponsored_cap (s : TwoLow v C rank O p t m h u g)
    (hm : Home v O t m) : TwoLow.SponsoredCap v O C p t m h g := by
  intro x hx want z A σ pose bare zc quiet
  obtain ⟨i,bid⟩ := want
  have bad : ¬ HomeMixed v O p t u := s.inside_mixed_closed hm hx bid
  unfold HomeMixed at bad
  push Not at bad
  obtain ⟨k,hk,c,cp,offer⟩ := bad
  obtain ⟨e,ne,pe⟩ := split_pair s.pair cp
  have high := (s.g_sponsor_centres pose pe ne hx hm hk offer bare zc quiet e (mem_insert_self ..)).2
  exact ⟨(atom_le s.trial.nn m (by simp : h ∈ ({h,e} : Finset G))).trans high.le,
    s.plain_sponsor_pays hm hx bid pose bare zc quiet⟩

#print axioms TwoLow.sponsored_cap
end EFXNPlusFive.CommonTopMenu
