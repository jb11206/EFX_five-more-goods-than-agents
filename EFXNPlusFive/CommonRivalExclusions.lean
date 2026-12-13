import EFXNPlusFive.CommonRivalConfine
import EFXNPlusFive.CommonRivalRelay

/-!
# Excluding the two alternative tickets on the deposited cone [1236 §2]

Use the real opposite relay. Its path remains disjoint when the first
path receives a triple, so its original request pays for h+x and the
remaining atom becomes the only pad.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s d n : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

set_option maxHeartbeats 1000000
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem cone_exclude (path : Walk (XArrow v O A p t) i n)
    (ft : f ∈ O t) (pt : pad ∈ O t) (fx : f ≠ x) (px : pad ≠ x) (fp : f ≠ pad)
    (cover : ({z,y} : Finset G) = {f,pad}) :
    value v n {b,f,g} < value v n (A n) := by
  obtain ⟨l,_,way,bid,out⟩ := R0.disjoint_relay
  obtain ⟨s,L,d⟩ := R0.cut
  have claim := (bid.trans_le (major_pair R0.trial.nn (R0.hz_ne R0.xt)
    (R0.highest.best l a (R0.pc R0.ap)))).le
  have bg : b ≠ g := fun eq => R0.spare.free p (eq ▸ R0.bp)
  have card : ({b,f,g} : Finset G).card = 3 := by
    rw [card_insert_of_notMem (by simp [R0.distinct_pt R0.bp ft,bg]),card_pair (R0.distinct_tg ft)]
  have sub : ({b,f,g} : Finset G) ⊆ insert b (insert g (O t)) := by
    simp [insert_subset_iff,ft]
  have core : ({b,f,g} : Finset G) ⊆ C := fun e he => R0.armset_core _ (sub he)
  apply lt_of_not_ge
  intro high
  apply R0.two_x_cross (pad:=pad) path high d.outside d.bare d.free (d.path.trans way)
    out claim d.pay d.cut (R0.tc R0.xt) (R0.tc pt) core _ _ _
    (R0.f_guard R0.initial sub card) (R0.m_triplet sub card)
  · intro e
    have eq : e ∈ ({z,y} : Finset G) ↔ e ∈ ({f,pad} : Finset G) := by rw [cover]
    rw [R0.alt_eq]
    simp only [mem_insert,mem_singleton] at eq ⊢
    tauto
  · intro e he
    have ew : e ≠ w := fun eq => R0.wc (eq ▸ core he)
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · simp [ew,R0.distinct_pt R0.bp pt,R0.he.symm,R0.distinct_pt R0.bp R0.xt]
    · simp [ew,fp,(R0.hz_ne ft).symm,fx]
    simp [ew,(R0.distinct_tg pt).symm,R0.toTwoLow.hg.symm,(R0.distinct_tg R0.xt).symm]
  · simp [px,(R0.hz_ne pt).symm]

theorem cone_noK (path : Walk (XArrow v O A p t) i n) :
    value v n {b,y,g} ≤ value v n (A n) :=
  (R0.cone_exclude path R0.yt R0.zt R0.xy.symm R0.zx R0.zy.symm (pair_comm _ _)).le

theorem cone_noJr (path : Walk (XArrow v O A p t) i n) :
    value v n {b,z,g} ≤ value v n (A n) :=
  (R0.cone_exclude path R0.zt R0.yt R0.zx R0.xy.symm R0.zy rfl).le

#print axioms cone_noK
#print axioms cone_noJr
end Rivals
end EFXNPlusFive.CommonTopMenu
