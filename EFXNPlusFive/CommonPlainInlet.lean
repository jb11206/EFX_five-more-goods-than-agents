import EFXNPlusFive.CommonPlainCentre
import EFXNPlusFive.CommonInnerGDeck
import EFXNPlusFive.CommonTopHighP

/-! The real sponsor and pair optimum for a disputed g+x.
The numerical consequence is derived only after both sides of the
same cut have been priced at p, not from different remounts. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

theorem Parts.same_left (a : Parts C P Q M) (b : Parts C K N M) :
    P ∪ Q = K ∪ N := by
  ext y
  rw [mem_union,mem_union]
  have p := a.ph y
  have q := a.th y
  have k := b.ph y
  have n := b.th y
  have c := a.cover y
  have d := b.cover y
  tauto

theorem Parts.same_value (a : Parts C P Q M) (b : Parts C K N M)
    (v : I → G → ℝ) (i : I) : value v i P + value v i Q = value v i K + value v i N := by
  unfold value
  rw [← sum_union (disjoint_left.mpr a.pt),← sum_union (disjoint_left.mpr b.pt),a.same_left b]

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_base : Parts C (O p) (insert g (O t)) (O m) := by
  have aux : Parts (insert g (O m)) ∅ {g} (O m) := by
    refine ⟨fun y => by simp,fun y hy => (notMem_empty y hy).elim,
      fun y hy => (notMem_empty y hy).elim,?_⟩
    intro y hy
    rw [mem_singleton.mp hy]
    exact s.spare.free m
  simpa using parts_of_old s.paid s.spare aux

theorem plain_g_parts (hx : x ∈ O t) : Parts C {x,g} (O p ∪ (O t).erase x) (O m) := by
  have sub : ({x,g} : Finset G) ⊆ insert g (O t) :=
    insert_subset (mem_insert_of_mem hx) (singleton_subset_iff.mpr (mem_insert_self ..))
  have erase : insert g (O t) \ ({x,g} : Finset G) = (O t).erase x := by
    ext y
    have old : y ∈ O t → y ≠ g := fun yt e => s.spare.free t (e ▸ yt)
    simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase]
    tauto
  rw [← erase]
  exact s.plain_base.discharge sub

theorem plain_sponsor (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g}) :
    ∃ z A σ, Pose v O p t m {x,g} (O m) A σ ∧ A p = {z} ∧
      z ∉ C ∧ (∀ k, k ≠ p → v k z ≤ value v k (O k)) ∧ v m h ≤ v m z := by
  obtain ⟨z,σ,A,zc,pose,bare,quiet⟩ := s.g_sponsor hx bid hm
  have bad := s.inside_mixed_closed hm hx bid
  change ¬ HomeMixed v O p t u at bad
  unfold HomeMixed at bad
  push Not at bad
  obtain ⟨k,hk,c,cp,offer⟩ := bad
  obtain ⟨e,ne,pe⟩ := split_pair s.pair cp
  have high := (s.g_sponsor_centres pose pe ne hx hm hk offer bare zc quiet e (mem_insert_self ..)).2
  exact ⟨z,A,σ,pose,bare,zc,quiet,(CommonTopRepair.atom_le s.trial.nn m
    (by simp : h ∈ ({h,e} : Finset G))).trans high.le⟩

theorem plain_pg_low (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (d : PlainPair v C O p t m (fun A => A p = {z}) P Q A σ)
    (quiet : ∀ k, k ≠ p → v k z ≤ value v k (O k)) (big : v m h ≤ v m z) :
    value v p (insert g (O t)) < v p h := by
  have under : value v p (O p) + value v p (insert g (O t)) < v p h + v p h := by
    rcases s.pair_plain_cases hm bad (hold_private s.paid quiet) d with ⟨guard,low⟩|⟨K,y,B,τ,sh⟩
    · rw [s.plain_base.same_value d.parts v p]
      obtain ⟨l,r⟩ := s.pair_centre_low hm bad d big guard low
      exact add_lt_add l r
    rw [s.plain_base.same_value (d.parts.complement sh.remain sh.xk) v p]
    obtain ⟨l,r⟩ := s.shift_centre_low hm bad sh quiet big
    exact add_lt_add l r
  exact lt_of_not_ge (fun high => (not_lt_of_ge
    (add_le_add (s.paid.paid p h s.highest.label) high)) under)

theorem plain_inlet (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g}) :
    ∃ z P Q A σ, z ∉ C ∧ (∀ k, k ≠ p → v k z ≤ value v k (O k)) ∧ v m h ≤ v m z ∧
      PlainPair v C O p t m (fun A => A p = {z}) P Q A σ ∧
      value v p (insert g (O t)) < v p h := by
  obtain ⟨z,B,τ,pose,bare,zc,quiet,big⟩ := s.plain_sponsor hm hx bid
  have pout : ¬ Home v O t p := fun path => (distinct s.paid).1 (s.psource.no_entry path).symm
  have xg : x ≠ g := fun eq => s.spare.free t (eq ▸ hx)
  obtain ⟨P,Q,A,σ,d⟩ := plain_choose (fun A => A p = {z}) pose (s.plain_g_parts hx)
    (card_pair xg) ⟨p,pout,mono_value s.trial.nn p subset_union_left⟩ bare
  exact ⟨z,P,Q,A,σ,zc,quiet,big,d,s.plain_pg_low hm (s.inside_mixed_closed hm hx bid) d quiet big⟩

end TwoLow
end EFXNPlusFive.CommonTopMenu
