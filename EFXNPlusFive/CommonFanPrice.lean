import EFXNPlusFive.CommonTopPBid

/-! The last t price cut [1000] §4. Instead of separately analysing
the five possible companions of h, we use the compulsory price of R
at t. It gives u+b ≤ x+y for the actual pads of both anchors. Every
exceptional head must therefore be u+w with w more costly than a.
-/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A : I → Finset G} {C P H E : Finset G} {rank : I → ℕ}
  {h u g a q r s : G} {p t m i j e k : I} {σ τ : Equiv.Perm I}
  {b z x y w : G} {d : I} {Q J : Finset G}
variable {R : Finset G} {c l : G}

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem name_three (size : R.card = 3) (xr : x ∈ R) (yr : y ∈ R) (wr : w ∈ R)
    (xy : x ≠ y) (xw : x ≠ w) (yw : y ≠ w) : R = {x,y,w} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset xr (insert_subset yr (singleton_subset_iff.mpr wr))) ?_
  rw [card_insert_of_notMem (show x ∉ ({y,w} : Finset G) by simp [xy,xw]),card_pair yw,size]

namespace PFrame
variable (D : PFrame v O p t m h u g z a b x y R A σ)
include D

theorem reserve_budget (F : Flip v C rank O p t m h u g z a b) :
    v t u + v t b ≤ v t x + v t y ∧ value v t {a,u} ≤ value v t {a,y,x} := by
  have cap := D.plain F t
  rw [D.state.home _ (.refl : Home v O t t)] at cap
  have total := F.budget D.fan
  have pay : v t u + v t b ≤ v t x + v t y := by linarith only [total,cap]
  refine ⟨pay,?_⟩
  rw [pair_price v t (F.au F.ap),
    triple_price v t (F.pt_ne F.ap D.fan.yt) (F.pads D.fan.xp).2.2.1 D.fan.xy.symm]
  linarith only [pay,F.trial.nn t b]

/-- An actual failed deletion of Grab must retain u. The other
retained pad w is a member of the old T, more expensive than a. -/
theorem offending (F : Flip v C rank O p t m h u g z a b) (cr : c ∈ R)
    (fail : ¬ Heads v t (Grab g R c) (value v t {a,y,x})) :
    ∃ w ∈ O t, u ∈ R.erase c ∧ w ∈ R.erase c ∧
      value v t {a,y,x} < value v t {u,w} ∧ v t a < v t w := by
  unfold Heads at fail
  push Not at fail
  obtain ⟨j,hj,high⟩ := fail
  have size : ((Grab g R c).erase j).card = 2 := by
    rw [card_erase_of_mem hj,D.grab_three F.toPStart cr]
  have sub := erase_subset j (Grab g R c)
  obtain ⟨q,l,ql,eq⟩ := card_eq_two.mp size
  rw [eq] at high sub
  have rest (k : G) (hk : k ∈ Grab g R c) (ku : k ≠ u) :
      k ∈ insert b (insert g (O t)) := by
    rcases mem_insert.mp hk with kg|kr
    · simp [kg]
    have kt := (mem_insert.mp (D.fan.sub (mem_erase.mp kr).2)).resolve_left ku
    simp only [mem_insert] at kt ⊢
    tauto
  have defect : ∃ w ∈ Grab g R c, w ≠ u ∧ u ∈ Grab g R c ∧
      value v t {a,y,x} < value v t {u,w} := by
    by_cases qu : q = u
    · subst q;exact ⟨l,sub (by simp),ql.symm,sub (by simp),high⟩
    by_cases lu : l = u
    · subst l
      rw [pair_comm q u] at high
      exact ⟨q,sub (by simp),qu,sub (by simp),high⟩
    exact (high.not_ge ((F.six_cap (rest q (sub (by simp)) qu)
      (rest l (sub (by simp)) lu)).trans (D.reserve_budget F).2)).elim
  obtain ⟨w,hw,wu,hu,gt⟩ := defect
  have more := (D.reserve_budget F).2.trans_lt gt
  rw [pair_price v t (F.au F.ap),pair_price v t wu.symm,add_comm (v t u)] at more
  have aw := lt_of_add_lt_add_right more
  have wg : w ≠ g := fun e => (aw.not_ge (e ▸ F.gz.trans F.big.1.le))
  have wb : w ≠ b := fun e => (aw.not_ge (e ▸ F.bz.trans F.big.1.le))
  have wr := (mem_insert.mp hw).resolve_left wg
  have wt := (mem_insert.mp ((mem_insert.mp (D.fan.sub (mem_erase.mp wr).2)).resolve_left wu)).resolve_left wb
  exact ⟨w,wt,(mem_insert.mp hu).resolve_left F.ug,wr,gt,aw⟩

theorem final_price (F : Flip v C rank O p t m h u g z a b) (cr : c ∈ R) :
    v t h ≤ value v t {a,y,x} ∧
      (Heads v t (Grab g R c) (value v t {a,y,x}) ∨
      ∃ w, O t = {x,y,w} ∧ R = {u,w,b} ∧ c = b ∧ Grab g R c = {u,w,g} ∧
        value v t {a,y,x} < value v t {u,w} ∧ v t a < v t w) := by
  obtain ⟨total,au⟩ := D.reserve_budget F
  refine ⟨F.high.le.trans au,?_⟩
  by_cases bill : Heads v t (Grab g R c) (value v t {a,y,x})
  · exact .inl bill
  right
  obtain ⟨w,wt,ur,wr,high,aw⟩ := D.offending F cr bill
  obtain ⟨uc,ue⟩ := mem_erase.mp ur
  obtain ⟨wc,we⟩ := mem_erase.mp wr
  have xw : x ≠ w := fun e => D.fan.out_x (e ▸ we)
  have yw : y ≠ w := fun e => D.fan.out_y (e ▸ we)
  have xu : x ≠ u := fun e => D.fan.out_x (e ▸ ue)
  have xb : x ≠ b := by
    intro eq
    rw [eq] at total
    have ycap := F.six_cap (show y ∈ insert b (insert g (O t)) by simp [D.fan.yt])
      (show w ∈ insert b (insert g (O t)) by simp [wt])
    have strict := ycap.trans_lt (au.trans_lt high)
    rw [pair_price v t yw,pair_price v t (F.tu wt).symm] at strict
    linarith only [strict,total]
  have xt := (mem_insert.mp ((mem_insert.mp D.fan.xp).resolve_left xu)).resolve_left xb
  have br : b ∈ R := by
    have loc : b ∈ insert u (insert b (O t)) := by simp
    rw [D.fan.all] at loc
    exact (mem_insert.mp ((mem_insert.mp loc).resolve_left xb.symm)).resolve_left
      (F.pt_ne F.bp D.fan.yt)
  have tt := name_three F.triple xt D.fan.yt wt D.fan.xy xw yw
  have rr := name_three D.fan.three ue we br (F.tu wt).symm F.bu.symm (F.pt_ne F.bp wt).symm
  have cb : c = b := by simpa [rr,uc.symm,wc.symm] using cr
  refine ⟨w,tt,rr,cb,?_,high,aw⟩
  rw [Grab,rr,cb,erase_insert_of_ne F.bu.symm,erase_insert_of_ne (F.pt_ne F.bp wt).symm,
    erase_singleton,insert_empty_eq]
  ext k
  simp only [mem_insert,mem_singleton]
  tauto

end PFrame
#print axioms PFrame.final_price
end
end EFXNPlusFive.CommonTopMenu
