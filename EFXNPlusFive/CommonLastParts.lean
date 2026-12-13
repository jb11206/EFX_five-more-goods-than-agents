import EFXNPlusFive.CommonTopPPrices

/-! The three literal boards of [999]. The same two positions t
and d change receipts; d is the *current* J holder, not necessarily
the buyer who installed J. Unchanged rows pay heads at their actual
receipts in A. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A : I → Finset G} {C P H E : Finset G} {rank : I → ℕ}
  {h u g a q r s : G} {p t m i j e k : I} {σ τ : Equiv.Perm I}
  {b z x y w : G} {d : I} {Q J : Finset G}

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem three_bills {c : ℝ} (nn : ∀ i z, 0 ≤ v i z) (yw : y ≠ w)
    (xy : value v i {x,y} ≤ c) (xw : value v i {x,w} ≤ c) (last : value v i {y,w} ≤ c) :
    Heads v i {x,y,w} c := by
  apply pad_heads nn (card_pair yw) last
  intro l hl
  rw [pair_comm]
  rcases mem_insert.mp hl with e|e
  · exact e ▸ xy
  exact (mem_singleton.mp e) ▸ xw

namespace Flip
variable (F : Flip v C rank O p t m h u g z a b)
include F

theorem last_distinct (tt : O t = {r,s,w}) :
    r ∈ O t ∧ s ∈ O t ∧ w ∈ O t ∧ r ≠ s ∧ r ≠ w ∧ s ≠ w := by
  have size := F.triple
  rw [tt] at size
  have small (x y : G) : ({x,y} : Finset G).card ≤ 2 := by
    simpa using (card_insert_le x ({y} : Finset G))
  refine ⟨by rw [tt];simp,by rw [tt];simp,by rw [tt];simp,?_,?_,?_⟩
  · intro eq
    rw [eq,insert_eq_of_mem (by simp)] at size
    exact (by have := small s w;omega)
  · intro eq
    rw [eq,insert_eq_of_mem (by simp)] at size
    exact (by have := small s w;omega)
  intro eq
  rw [eq,insert_eq_of_mem (mem_singleton_self w)] at size
  have := small r w
  omega

theorem last_four : Parts C {h,b} (insert g (O t)) {a,u} := by
  have base := F.toTwoLow.pad_parts.swap
  rw [F.pp,show ({u,a,b} : Finset G) = {b,a,u} by ext;simp only [mem_insert,mem_singleton];tauto]
    at base
  have shift := base.release (show b ∉ ({a,u} : Finset G) by simp [F.ab.symm,F.bu])
  rw [show ({b,h,g} : Finset G) = {g,h,b} by ext;simp only [mem_insert,mem_singleton];tauto]
    at shift
  exact shift.back (by simp [F.toTwoLow.hg.symm,F.bg.symm])

theorem last_three (tt : O t = {r,s,w}) : Parts C {h,b} {a,u,r} {w,g,s} := by
  obtain ⟨rt,st,wt,rs,rw',sw⟩ := F.last_distinct tt
  have base := F.last_four
  rw [tt,insert_comm g r] at base
  have shift := base.release (show r ∉ ({g,s,w} : Finset G) by simp [F.tg rt,rs,rw'])
  rw [show ({r,a,u} : Finset G) = {a,u,r} by ext;simp only [mem_insert,mem_singleton];tauto,
    show ({g,s,w} : Finset G) = {w,g,s} by ext;simp only [mem_insert,mem_singleton];tauto] at shift
  exact shift

theorem last_original (tt : O t = {r,s,w}) : Parts C {h,b} {u,w,g} {a,s,r} := by
  obtain ⟨rt,st,wt,rs,rw',sw⟩ := F.last_distinct tt
  have base := (F.last_three tt).flip
  rw [show ({w,g,s} : Finset G) = {s,w,g} by ext;simp only [mem_insert,mem_singleton];tauto]
    at base
  have shift := base.release (show s ∉ ({w,g} : Finset G) by simp [sw,F.tg st])
  rw [show ({s,a,u,r} : Finset G) = {u,a,s,r} by
    ext;simp only [mem_insert,mem_singleton];tauto] at shift
  exact shift.release (by simp [(F.au F.ap).symm,(F.tu st).symm,(F.tu rt).symm])

theorem last_exchange (D : Pose v O p t m {h,b} {u,w,g} A σ) (hd : σ d = m)
    (S : Parts C {h,b} Q J) (oldQ : Early.Guarded v A Q) (oldJ : Early.Guarded v A J)
    (highT : v t h ≤ value v t Q) (highD : v d h ≤ value v d J)
    (testT : Heads v t J (value v t Q)) (testD : Heads v d Q (value v d J)) : False := by
  obtain ⟨pt,pm,tm⟩ := distinct F.paid
  have cap := F.toTwoLow.at_high F.toTwoLow.h_core (F.pc F.bp)
  apply F.trial.no
  apply board_finish F.trial.nn F.paid S σ
  intro i
  by_cases it : i = t
  · subst i
    rw [D.frozen.hole,show board O p t m {h,b} Q J t = Q by simp [board,pt.symm]]
    exact ⟨Heads.raise (cap t) highT,self_heads F.trial.nn t Q,testT⟩
  by_cases id' : i = d
  · subst i
    rw [hd,show board O p t m {h,b} Q J m = J by simp [board,pm.symm,tm.symm]]
    exact ⟨Heads.raise (cap d) highD,testD,self_heads F.trial.nn d J⟩
  have im : σ i ≠ m := fun eq => id' (σ.injective (eq.trans hd.symm))
  have nt : σ i ≠ t := fun eq => it (σ.injective (eq.trans D.frozen.hole.symm))
  have same : board O p t m {h,b} Q J (σ i) = A i := by
    by_cases ip : σ i = p
    · rw [D.left ip];simp [board,ip]
    rw [D.aside ip im]
    simp [board,ip,nt,im]
  rw [same]
  exact ⟨Heads.raise (cap i) ((F.paid.paid i h F.toTwoLow.h_core).trans (D.rise i)),
    oldQ i,oldJ i⟩

end Flip
#print axioms Flip.last_exchange
end
end EFXNPlusFive.CommonTopMenu
