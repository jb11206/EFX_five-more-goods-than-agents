import EFXNPlusFive.CommonTopPVoucher

/-! Two ways to close a bare-source fallback. A truncation can pay P
without a utility increase at that endpoint. If the D holder stayed
put, move D to t and pair the actual bare source with z instead. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B N : I → Finset G} {Q J Y : Finset G} {q y w c d l : G} {s : I}
variable {d₀ d₁ : I} {X : Finset I}


namespace PStart
variable (F : PStart v C rank O p t m h u g z a b)
include F

theorem raw_bill (K : Trident C A t d₀ e r (Ticket O t g z) (O m) (O p))
    (pool : A t = {q,z}) {Y : Finset G}
    (high : v i h ≤ value v i Y)
    (paid : Heads v i (Ticket O t g z) (value v i Y))
    (bare : v i q ≤ value v i Y) : Fits v A i Y := by
  intro j
  by_cases jt : j = t
  · rw [jt,pool]
    exact pair_heads F.trial.nn bare ((F.highest.best i z F.zc).trans high)
  by_cases jd : j = d₀
  · rw [jd,K.left];exact paid
  by_cases je : j = e
  · rw [je,K.middle];exact Heads.raise (F.m_bill _) high
  by_cases jr : j = r
  · rw [jr,K.right];exact Heads.raise (F.toTwoLow.P_heads _) high
  obtain ⟨l,_,eq⟩ := K.other _ jt jd je jr
  rw [eq];exact bare_heads ((F.trial.nn _ _).trans high)

theorem cut (D : Pose v O p t m (Ticket O t g z) (O m) A σ)
    (src : OuterSource v O t A s) (np : σ s ≠ p) (nm : σ s ≠ m)
    (eq : A s = {q}) (out : q ∉ C) (cost : Voucher v O p t k h g z q)
    (ft : τ t = t) (endpt : τ k = s)
    (way : (∀ i, i ≠ k → τ i = i ∨ Arrow v A i (τ i)) ∨
      (τ s = σ.symm p ∧ ∀ i, i ≠ k → i ≠ s → τ i = i)) : False := by
  let V := Function.update A s (O p) ∘ τ
  let Z := Function.update V t ({q,z} : Finset G)
  let d := τ.symm (σ.symm p)
  let e := τ.symm (σ.symm m)
  have L := F.toTwoLow
  have nn := F.trial.nn
  have st : s ≠ t := fun e => src.1 (e ▸ (.refl : Home v O t t))
  have dt : d ≠ t := by
    intro same
    have p' : σ (τ d) = p := by simp [d]
    rw [same,ft,D.frozen.hole] at p'
    exact (distinct L.paid).1 p'.symm
  have dk : d ≠ k := by
    intro same
    have p' : σ (τ d) = p := by simp [d]
    rw [same,endpt] at p'
    exact np p'
  have move : V = Function.update A s (O p) ∘ τ := rfl
  have fresh : z ∉ O p := fun hz => F.pt_ne hz F.zt rfl
  have qz : q ≠ z := fun eq => out (eq ▸ F.zc)
  obtain ⟨cov,uniq⟩ := D.full L.paid F.parts
  have total (y) : count Z y = 1 :=
    release_count (counted cov uniq) eq st qz fresh move ft y
  have cover := found total
  have unique (i j y) := unique_of_count (B := Z) (i := i) (j := j) (total y).le
  have K : Trident C Z t d e k (Ticket O t g z) (O m) (O p) := by
    have tri := D.bare_slots L.paid st np nm out move ft z
    rw [← τ.eq_symm_apply.mpr endpt] at tri
    exact tri
  have pool : Z t = {q,z} := Function.update_self ..
  have old (i j) (jt : j ≠ t) : Heads v i (Z j) (value v i (O i)) := by
    simp only [Z,Function.update_of_ne jt]
    exact D.bare_heads_old L.paid F.guard (fun i => L.paid.efx i m)
      (fun i => L.paid.efx i p) move ft i j jt
  have source := D.aside_whole src np nm
  rw [eq] at source
  have old_price (i) (Y : Finset G) (up : value v i (A i) ≤ value v i Y) :
      Fits v Z i Y := by
    have rise := (D.rise i).trans up
    have bare := source i
    rw [value,sum_singleton] at bare
    exact F.raw_bill K pool ((L.paid.paid i h L.h_core).trans rise)
      (Heads.raise (F.guard i) rise) (bare.trans up)
  have purchase : Fits v Z k (Z k) := by
    rw [K.right]
    exact F.raw_bill K pool cost.own_h cost.own_d cost.own_q
  have actual (i) (it : i ≠ t) (ik : i ≠ k) : Z i = A (τ i) := by
    have ns : τ i ≠ s := fun same => ik (τ.injective (same.trans endpt.symm))
    simp only [Z,V,Function.update_of_ne it,Function.comp_apply,Function.update_of_ne ns]
  rcases way with better|⟨ds,stay⟩
  · have inc (i) (it : i ≠ t) (ik : i ≠ k) :
        Z i = A i ∨ value v i (A i) < value v i (Z i) := by
      rw [actual i it ik]
      exact (better i ik).imp (fun eq => congrArg A eq) id
    have seats (i) (it : i ≠ t) : Fits v Z i (Z i) := by
      by_cases ik : i = k
      · exact ik ▸ purchase
      apply old_price
      rcases inc i it ik with eq|lt
      · rw [eq]
      exact lt.le
    have start : ∃ i, Fits v Z i (Z t) := by
      refine ⟨σ s,?_⟩
      intro j
      by_cases jt : j = t
      · rw [jt];exact covered nn le_rfl
      apply Heads.raise (old _ _ jt)
      rw [← D.aside np nm,eq,pool]
      exact mono_value nn _ (by simp)
    have bid : value v d (O d) < value v d (Ticket O t g z) := by
      rcases inc d dt dk with same|gain
      · exact F.owner D.more (same.symm.trans K.left)
      rw [K.left] at gain
      exact (D.rise d).trans_lt gain
    exact F.tandem ⟨cover,unique,seats,start⟩ K old (fun _ => L.P_heads t) bid (Subset.refl _)
  have sd : s = d := τ.eq_symm_apply.mpr ds
  have ready (i) : Fits v Z i (Z (Equiv.swap s t i)) := by
    by_cases is' : i = s
    · rw [is',Equiv.swap_apply_left,pool]
      exact old_price _ _ (by rw [eq];exact mono_value nn _ (by simp))
    by_cases it : i = t
    · rw [it,Equiv.swap_apply_right,sd,K.left]
      exact F.raw_bill K pool F.thigh (covered nn le_rfl) cost.old_q
    rw [Equiv.swap_apply_of_ne_of_ne is' it]
    by_cases ik : i = k
    · exact ik ▸ purchase
    rw [actual i it ik,stay i ik is']
    exact old_price _ _ le_rfl
  apply F.trial.no
  apply exists_efx_of_bundles v (Z ∘ Equiv.swap s t)
  · intro y
    obtain ⟨w,hw⟩ := cover y
    exact ⟨(Equiv.swap s t).symm w,by simpa using hw⟩
  · exact fun i j x hi hj => (Equiv.swap s t).injective (unique _ _ x hi hj)
  exact fun i j => ready i (Equiv.swap s t j)

end PStart

#print axioms PStart.cut

end
end EFXNPlusFive.CommonTopMenu
