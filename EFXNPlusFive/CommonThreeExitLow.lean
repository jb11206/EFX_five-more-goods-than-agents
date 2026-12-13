import EFXNPlusFive.CommonRivalStock
import EFXNPlusFive.CommonThreePrices
import EFXNPlusFive.CommonDepositChoice

/-!
# Both triples are cheap at p [1843 §2]

The inside pair stays at its actual chosen slot and is padded by z.
The crossed ticket stays in place. Both triples are tested explicitly;
the second is not classed as a regular pair.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o j' : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s L α : G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem Switch.low_both (turn : R0.Switch V ρ l)
    (start : Starting v O t m a u d s)
    (run : Chosen v O d (InsideY v O t m) (fun D => D = {a,u}) {a,u} π)
    (ar : π r = d) (mn : Heads v m {z,a,u} (v m w))
    (bills : ∀ i, OffThree p t m i → Heads v i {z,a,u} (value v i (switched V π d {a,u} i)))
    (cheap_t : value v t {z,a,u} ≤ v t s)
    (cheap : ¬ v p h ≤ max (value v p {z,a,u}) (value v p {b,x,g})) : False := by
  let W := switched V π d {a,u}
  let N : Finset G := {z,a,u}
  let U : Finset G := {s,w,h,y}
  let W' := swapIn W r N
  let H := board W' p t m {h,y} {s} {w}
  have slot : W r = {a,u} := by simp [W,switched,ar]
  have or' := R0.y_off (run.pre r (by rw [ar];exact start.path.1))
  have rack := Switch.positive_board R0 turn start run.toMount
  have part := Switch.s_parts R0 turn start
  have zfree : z ∉ U := by
    have zs : z ≠ s := fun eq => part.ph z (mem_singleton.mpr eq) (by simp)
    have zw : z ≠ w := fun eq => part.th z (mem_singleton.mpr eq) (by simp)
    simp [U,zs,zw,(R0.hz_ne R0.zt).symm,R0.zy]
  have pool : ({s,w,h,z,y} : Finset G) = insert z U := by
    ext f;simp only [U,mem_insert,mem_singleton];tauto
  have new : Wake.Stock p t m U W' := by
    have old := (Wake.owner rack).pad or' (show z ∈ ({s,w,h,z,y} : Finset G) by simp) pool zfree
    change Wake.Stock p t m U (swapIn W r (insert z (W r))) at old
    rw [slot] at old
    exact old
  have live : Parts U {s} {w} {h,y} := by
    have sub : ({h,y} : Finset G) ⊆ {h,z,y} := by simp
    exact ⟨fun _ => by simp only [U,mem_insert,mem_singleton],part.pt,
      fun i a' h' => part.ph _ a' (sub h'),fun i a' h' => part.th _ a' (sub h')⟩
  obtain ⟨cov,uniq⟩ := new.real live.reverse
  have pp : H p = {h,y} := by simp [H,board]
  have mm : H m = {w} := by simp [H,board,rack.sep.symm,rack.vacant.2.symm]
  have tt : H t = {s} := by simp [H,board,rack.vacant.1]
  have oo (n) (on' : OffThree p t m n) : H n = W' n := by
    simp [H,board,on'.1.1,on'.1.2,on'.2]
  have paid (n : I) : Pays v (fun i => v i h) {b,x,g} n (value v n (H n)) ∧
      Heads v n N (value v n (H n)) := by
    by_cases np : n = p
    · rw [np,pp]
      have high : v p h ≤ value v p {h,y} := atom_le R0.trial.nn p (by simp)
      have cost := (le_of_not_ge cheap).trans high
      exact ⟨⟨high,heads_of_ge R0.trial.nn ((le_max_right _ _).trans cost)⟩,
        heads_of_ge R0.trial.nn ((le_max_left _ _).trans cost)⟩
    by_cases nm : n = m
    · rw [nm,mm,value,sum_singleton];exact ⟨R0.j_pay_m,mn⟩
    by_cases nt : n = t
    · rw [nt,tt,value,sum_singleton]
      exact ⟨(R0.j_pay_at t).mono start.gains.le,heads_of_ge R0.trial.nn cheap_t⟩
    have on' : OffThree p t m n := ⟨⟨np,nm⟩,nt⟩
    have more : value v n (W n) ≤ value v n (H n) := by
      rw [oo _ on']
      by_cases nr : n = r
      · rw [nr,slot,show W' r = N from swapIn_self ..]
        exact mono_value R0.trial.nn _ (subset_insert _ _)
      rw [show W' n = W n from swapIn_off _ nr]
    exact ⟨(rack.paid n on'.1 nt).mono more,Heads.raise (bills n on') more⟩
  apply R0.trial.no
  apply exists_efx_of_bundles v H cov uniq
  intro n j
  obtain ⟨pay,payN⟩ := paid n
  by_cases jp : j = p
  · rw [jp,pp]
    exact pair_heads R0.trial.nn pay.1 ((R0.highest.best n y (R0.tc R0.yt)).trans pay.1)
  by_cases jm : j = m
  · rw [jm,mm];exact bare_heads ((R0.trial.nn n h).trans pay.1)
  by_cases jt : j = t
  · rw [jt,tt];exact bare_heads ((R0.trial.nn n h).trans pay.1)
  rw [oo j ⟨⟨jp,jm⟩,jt⟩]
  by_cases jr : j = r
  · rw [jr,show W' r = N from swapIn_self ..];exact payN
  rw [show W' j = W j from swapIn_off _ jr]
  exact Wake.normal R0.trial.nn (rack.shape j ⟨jp,jm⟩ jt) pay

#print axioms Switch.low_both
end Rivals
end EFXNPlusFive.CommonTopMenu
