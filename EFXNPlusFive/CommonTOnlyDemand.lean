import EFXNPlusFive.CommonTOnlyRegion
import EFXNPlusFive.CommonTopExterior

/-! The original demanded proper head has two or three actual goods.
Its disjointness from the witnessed G-pair eliminates the p cone. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C J : Finset G}
  {p t m i j k : I} {rank : I → ℕ} {h u g a b : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem exterior_minimum (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (off : ¬ Home v O t i) (bid : value v i (O i) < value v i {a,u}) :
    ∃ J ⊆ insert b (O t), b ∈ J ∧ 2 ≤ J.card ∧ J.card ≤ 3 ∧
      Early.Guarded v O J ∧ Early.Wanted v O J := by
  classical
  have bad := s.exterior_head ha hb ab off bid
  unfold Early.Guarded at bad
  push Not at bad
  obtain ⟨k,x,hx,price⟩ := bad
  obtain ⟨J,sub,ne,⟨l,bill⟩,guard⟩ := Early.minimal_ticket s.trial.nn
    ((insert b (O t)).erase x) ⟨k,price⟩
  have within := sub.trans (erase_subset x _)
  have bc := (s.paid.active p (by simp)).2 hb
  have core : J ⊆ C := within.trans <| insert_subset bc (s.paid.active t (by simp)).2
  have desc : b ∈ J := by
    by_contra no
    have le : J ⊆ O t := fun z hz => (mem_insert.mp (within hz)).resolve_left (fun e => no (e ▸ hz))
    exact (not_lt_of_ge ((mono_value s.trial.nn l le).trans (s.tsource l))) bill
  have size : 2 ≤ J.card := by
    by_contra! tiny
    obtain ⟨y,yes⟩ := card_eq_one.mp (show J.card = 1 by have := card_pos.mpr ne;omega)
    have paid := s.paid.paid l y (core (by simp [yes]))
    exact (not_lt_of_ge paid) (by simpa only [yes,value,sum_singleton] using bill)
  have bt : b ∉ O t := fun owns => (distinct s.paid).1 (s.paid.unique _ _ b hb owns)
  have same : ((insert b (O t)).erase x).card = 3 := by
    rw [card_erase_of_mem hx,card_insert_of_notMem bt,s.triple]
  have upper := card_le_card sub
  exact ⟨J,within,desc,size,by omega,guard,⟨l,bill⟩⟩

theorem exterior_head_no_p (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (jz : TOnly v O p t m j) (gBid : value v j (O j) < value v j {a,g})
    (sub : J ⊆ insert b (O t)) (size : 2 ≤ J.card)
    (guard : Early.Guarded v O J) (claim : value v k (O k) < value v k J) :
    ¬ Home v O p k := by
  intro kp
  have ac := (s.paid.active p (by simp)).2 ha
  have bc := (s.paid.active p (by simp)).2 hb
  have Jc : J ⊆ C := sub.trans <| insert_subset bc (s.paid.active t (by simp)).2
  have ag : a ≠ g := fun e => s.spare.free p (e ▸ ha)
  have tg : Disjoint ({a,g} : Finset G) J := by
    rw [Finset.disjoint_left]
    intro y hyy hy
    rcases mem_insert.mp hyy with rfl|e
    · rcases mem_insert.mp (sub hy) with e|own
      · exact ab e
      exact (distinct s.paid).1 (s.paid.unique _ _ _ ha own)
    · have eq := mem_singleton.mp e
      subst y
      rcases mem_insert.mp (sub hy) with e|own
      · exact s.spare.free p (e.symm ▸ hb)
      exact s.spare.free t own
  apply s.trial.no_dual (r:=t) (t:=p) (by simp) (by simp) (distinct s.paid).1.symm
    (insert_subset ac (singleton_subset_iff.mpr s.spare.mem)) Jc
    (card_pair ag).ge size tg _ (s.pair_guarded ac s.spare.mem) guard jz.1 kp jz.2.1 gBid claim.le
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · rcases mem_insert.mp hz with rfl|eq
    · exact .inr (.inl ha)
    exact .inr (.inr ((mem_singleton.mp eq).symm ▸ s.spare.free))
  rcases mem_insert.mp (sub hz) with rfl|hz
  · exact .inr (.inl hb)
  exact .inl hz

theorem m_cone_g_pair (hc : a ∈ C) (path : Home v O m k) :
    value v k {a,g} ≤ value v k (O k) :=
  (major_pair s.trial.nn s.hg (s.highest.best k a hc)).trans (s.shut_m k path)
end TwoLow

#print axioms TwoLow.exterior_minimum
#print axioms TwoLow.exterior_head_no_p
end EFXNPlusFive.CommonTopMenu
