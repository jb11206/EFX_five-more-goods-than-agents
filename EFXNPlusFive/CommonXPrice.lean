import EFXNPlusFive.CommonXSponsor
import EFXNPlusFive.CommonTOnlyFirstBill
import EFXNPlusFive.CommonTOnlyHead

/-! Pricing the final P+g terminal directly at m. Once b+T pairs are
guarded, the actual suffix trial caps all b+V triples. A single failed
T+g bill then forces T above h and g above b. No comparison with a
second private label enters this argument. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem exterior_b_triple
    (inside : Home v O t m) (off : ¬ Home v O t i)
    (rr : r ∉ ({p,t,m} : Finset I)) (old : O r = {x}) (ri : Home v O r i)
    (priv : ∀ l, l ≠ p → v l x ≤ value v l (O l))
    (xp : value v p (O p) < v p x)
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (jz : TOnly v O p t m j)
    (bid : value v i (O i) < value v i {a,u})
    (want : value v j (O j) < value v j {a,g})
    (high : v m h ≤ v m x)
    (paid_b : ∀ l q, q ∈ O t → value v l {b,q} ≤ value v l (O l))
    (hz : z ∈ O t) :
    value v m (insert b ((O t).erase z)) < v m x := by
  apply lt_of_not_ge
  intro expensive
  let R := insert b ((O t).erase z)
  have ac := (L.paid.active p (by simp)).2 ha
  have uc := (L.paid.active m (by simp)).2 L.at_u
  have zc := (L.paid.active t (by simp)).2 hz
  have oldBill (l : I) : Heads v l R (value v l (O l)) := by
    apply pad_heads L.trial.nn (by rw [card_erase_of_mem hz,L.triple]) (L.paid.efx l t z hz)
    intro q hq
    rw [pair_comm q b]
    exact paid_b _ _ (mem_erase.mp hq).2
  have all (l : I) {w : ℝ} (xx : v l x ≤ w) (hh : v l h ≤ w) (bm : Heads v l R w) :
      FourHeads v {a,u} {x,z} {h,g} R l w :=
    ⟨pair_heads L.trial.nn xx ((L.highest.best _ _ zc).trans hh),
      L.fund_core_pair L.highest.label L.spare.mem hh,bm,L.fund_core_pair ac uc hh⟩
  have jp := want.le.trans (major_pair L.trial.nn L.hg (L.highest.best j a ac))
  have pp := atom_le L.trial.nn p (mem_insert_self x {z})
  have pf := xp.le.trans pp
  apply L.exterior_private_trial (P:={x,z}) (M:=R) inside off rr old ri jz bid.le jp
  · intro d hd
    simp only [mem_insert,(L.exterior_parts ha hb ab).cover d,R,mem_singleton,mem_erase] at hd ⊢
    grind only
  · have r3 : R.card ≤ 3 := by
      have cap := card_insert_le b ((O t).erase z)
      rw [card_erase_of_mem hz,L.triple] at cap
      exact cap
    have zp := cost_two x z
    have tg := cost_two h g
    have kd := cost_two a u
    omega
  · exact all p pp ((L.paid.paid p h L.highest.label).trans pf) (Heads.raise (oldBill p) pf)
  · exact all m expensive (high.trans expensive) (self_heads L.trial.nn _ _)
  exact fun l lp _ => all l (priv l lp) (L.paid.paid l h L.highest.label) (oldBill l)

theorem fail_bill
    (tv : value v m (O t) ≤ v m x) (hv : value v m {h,g} ≤ v m x)
    (fail : ¬ Heads v m (insert g (O t)) (v m x)) :
    v m h < value v m (O t) ∧ ∃ z ∈ O t, v m x < value v m (Alt O t g z) := by
  unfold Heads at fail
  push Not at fail
  obtain ⟨z,hz,gt⟩ := fail
  have gz : g ≠ z := by
    intro e
    rw [← e,erase_insert (L.spare.free t)] at gt
    exact tv.not_gt gt
  rw [erase_insert_of_ne gz] at gt
  have zt := (mem_insert.mp hz).resolve_left gz.symm
  refine ⟨?_,z,zt,gt⟩
  have full := hv.trans_lt gt
  rw [pair_price _ _ L.hg,value,sum_insert (show g ∉ (O t).erase z from
    fun e => L.spare.free t (mem_erase.mp e).2),add_comm (v m g)] at full
  exact (lt_of_add_lt_add_right full).trans_le (mono_value L.trial.nn m (erase_subset z (O t)))

theorem m_terminal
    (inside : Home v O t m)
    (paid_g : ∀ i q, q ∈ O t → value v i {q,g} ≤ value v i (O i))
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (tv : value v m (O t) ≤ v m x) (hv : value v m {h,g} ≤ v m x)
    (fail : ¬ Heads v m (insert g (O t)) (v m x))
    (limits : ∀ z ∈ O t, value v m (insert b ((O t).erase z)) ≤ v m x) :
    v m h < value v m (O t) ∧ v m b < v m g ∧
    Heads v m (insert g (O p)) (value v m (O t)) := by
  obtain ⟨ht,z,hz,dear⟩ := L.fail_bill tv hv fail
  have bt : b ∉ O t := fun e => (distinct L.paid).1 (L.paid.unique _ _ _ hb e)
  have bg : v m b < v m g := by
    have cmp := (limits z hz).trans_lt dear
    rw [Alt,value,value,sum_insert (show b ∉ (O t).erase z from fun e => bt (mem_erase.mp e).2),
      sum_insert (show g ∉ (O t).erase z from fun e => L.spare.free t (mem_erase.mp e).2)] at cmp
    exact lt_of_add_lt_add_right cmp
  refine ⟨ht,bg,pad_heads L.trial.nn L.pair ?_
    fun _ hc => (L.arm_low paid_g inside ht.le hc).le.trans ht.le⟩
  have pp : O p = {a,b} :=
    (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [L.pair,card_pair ab])).symm
  have ag : a ≠ g := fun e => L.spare.free p (e ▸ ha)
  apply le_trans _ ((L.arm_low paid_g inside ht.le ha).le.trans ht.le)
  rw [pp,pair_price _ _ ab,pair_price _ _ ag]
  exact add_le_add le_rfl bg.le

theorem p_terminal {l : I} (pl : Home v O p l) :
    Heads v l (insert g (O p)) (value v l (O l)) := by
  apply pad_heads L.trial.nn L.pair (L.psource l)
  intro c hc
  have cg : c ≠ g := fun e => L.spare.free p (e ▸ hc)
  have cc := (L.paid.active p (by simp)).2 hc
  exact L.trial.no_local (r:=p) (by simp) L.spare.mem L.spare.free
    (insert_subset (mem_insert_of_mem hc) (singleton_subset_iff.mpr (mem_insert_self g (O p))))
    (card_pair cg).ge (L.pair_guarded cc L.spare.mem) pl

end TwoLow
#print axioms TwoLow.exterior_b_triple
#print axioms TwoLow.m_terminal
#print axioms TwoLow.p_terminal
end
end EFXNPlusFive.CommonTopMenu

