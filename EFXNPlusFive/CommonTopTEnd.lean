import EFXNPlusFive.CommonTopTHigh

/-! [1361] §2 and [1379] §5. Discharge the final missing seat. This also excludes a sole original p buyer. -/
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

open EFXNPlusFive.CommonReach
variable {R U V W : Finset G}

variable {K : Finset G}

namespace TMarket
variable (S : TMarket v C rank O p t m h u g a b ρ)
include S

theorem low (xt : x ∈ O t) (F : TChosen v O p t m h g b (insert b ((O t).erase x)) σ) :
    False := by
  obtain ⟨pt,pm,tm⟩ := distinct S.paid
  let δ := (Equiv.swap p m).trans (Equiv.swap p t)
  have dp : δ p = m := by simp [δ,Equiv.swap_apply_of_ne_of_ne pm.symm tm.symm]
  have dm : δ m = t := by simp [δ]
  have dt : δ t = p := by simp [δ,Equiv.swap_apply_of_ne_of_ne pt.symm tm]
  have fixed (i) (ip : i ≠ p) (it : i ≠ t) (im : i ≠ m) : δ i = i := by
    simp [δ,Equiv.swap_apply_of_ne_of_ne ip im,Equiv.swap_apply_of_ne_of_ne ip it]
  let d := σ.symm t
  have atd : σ d = t := σ.apply_symm_apply _
  have dz := F.pre d (by rw [atd];exact S.tz)
  let π := (σ.trans ρ).trans δ
  have dest : π d = p := by simp only [π,Equiv.trans_apply,atd,S.fixed t S.tz,dt]
  have rest (i) (iz : TOnly v O p t m i) (id : i ≠ d) :
      π i = σ i ∧ π i ≠ t ∧ π i ≠ m := by
    have sz := F.stays i iz
    have st : σ i ≠ t := fun e => id (σ.injective (e.trans atd.symm))
    have eq : π i = σ i := by
      simp only [π,Equiv.trans_apply,S.fixed _ sz,fixed _ sz.np st sz.nm]
    exact ⟨eq,by rw [eq];exact st,by rw [eq];exact sz.nm⟩
  have only (i) (iz : TOnly v O p t m i) : π i ≠ t ∧ π i ≠ m := by
    by_cases id : i = d
    · rw [id,dest]; exact ⟨pt,pm⟩
    exact (rest i iz id).2
  have old (j : I) (z : G) (jz : TOnly v O p t m j) (np : π j ≠ p)
      (_ : π j ≠ t) (_ : π j ≠ m) (eq : O (π j) = {z}) : ∃ i, TOnly v O p t m i ∧ O i = {z} := by
    have jd : j ≠ d := fun e => np (by rw [e];exact dest)
    exact ⟨π j,by rw [(rest j jz jd).1];exact F.stays j jz,eq⟩
  let A := board O p t m (insert g (O p)) (O t) (O m) ∘ π
  have at_d : A d = insert g (O p) := by simp [A,dest,board]
  have reach : ∃ i, TOnly v O p t m i ∧ v i h ≤ value v i (insert g (O p)) ∧
      Heads v i (O t) (value v i (insert g (O p))) := by
    obtain ⟨j,jz,want⟩ := S.demand
    have sub : ({a,g} : Finset G) ⊆ insert g (O p) :=
      insert_subset (mem_insert_of_mem S.ap) (singleton_subset_iff.mpr (mem_insert_self _ _))
    have up := want.le.trans (mono_value S.trial.nn j sub)
    exact ⟨j,jz,(S.paid.paid j h S.h_core).trans up,Heads.raise (S.paid.efx j t) up⟩
  apply S.trial.no
  apply S.t_only_finish π S.final_parts dz dest _ only old reach
  intro i id
  change Can v h (O t) A d i i
  rw [Can,at_d]
  by_cases im : i = m
  · subst i
    have fm := F.fixed m (fun hz => hz.nm rfl)
    have mm : π m = t := by simp only [π,Equiv.trans_apply,fm,S.fm,dm]
    rw [show A m = O t by simp [A,mm,board,pt.symm]]
    exact ⟨S.mpay.1,self_heads S.trial.nn m _,S.mpay.2⟩
  have both : value v i (O i) ≤ value v i (A i) ∧ Heads v i (insert g (O p)) (value v i (A i)) := by
    by_cases iz : TOnly v O p t m i
    · have sz := F.stays i iz
      have st : σ i ≠ t := fun e => id (σ.injective (e.trans atd.symm))
      have eq : A i = seated O t (insert b ((O t).erase x)) σ i := by
        simp [A,(rest i iz id).1,board,sz.np,st,sz.nm,seated,swapIn]
      rw [eq]
      exact ⟨F.gain i,old_pad S.trial.nn S.pair ((S.psource i).trans (F.gain i))
        (fun y hy => S.highest.best i y ((S.paid.active p (by simp)).2 hy)) S.hg
        (S.block F xt (.inr ⟨rfl,rfl⟩) iz)⟩
    obtain ⟨nt,nm,_⟩ := S.apart iz im
    have up : value v i (O i) ≤ value v i (A i) := by
      have pi : π i = δ (ρ i) := by simp only [π,Equiv.trans_apply,F.fixed _ iz]
      have rise := S.up i im
      by_cases ip : ρ i = p
      · rw [ip,swapIn_self] at rise
        have eq : A i = {h,u} := by simp [A,pi,ip,dp,board,pm.symm,tm.symm,S.topPair]
        rw [eq]
        exact rise.trans (major_pair S.trial.nn S.hu (S.highest.best i a ((S.paid.active p (by simp)).2 S.ap)))
      rw [swapIn_off {a,u} ip] at rise
      simpa only [A,Function.comp_apply,pi,fixed _ ip nt nm,board,ite_eq_right ip,
        ite_eq_right nt,ite_eq_right nm] using rise
    exact ⟨up,Heads.raise (S.nonZ iz) up⟩
  exact ⟨(S.paid.paid i h S.h_core).trans both.1,Heads.raise (S.paid.efx i t) both.1,both.2⟩

theorem impossible : False := by
  obtain ⟨J,σ,F⟩ := S.start
  rcases F.ok with eq|⟨x,xt,eq⟩
  · subst J;exact S.high F
  subst J;exact S.low xt F

end TMarket

theorem TwoLow.t_only_end (L : TwoLow v C rank O p t m h u g)
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (off : ¬ Home v O t i) (bid : value v i (O i) < value v i {a,u})
    (tj : TOnly v O p t m j) (want : value v j (O j) < value v j {a,g})
    (bank : ∀ x ∈ O t, Whole v O {b,x})
    (mpay : v m h ≤ value v m (O t) ∧ Heads v m (insert g (O p)) (value v m (O t)))
    (ρ : Equiv.Perm I) (fixed : ∀ i, TOnly v O p t m i → ρ i = i) (fm : ρ m = m)
    (up : ∀ i, i ≠ m → value v i (O i) ≤ value v i (swapIn O p {a,u} (ρ i))) : False :=
  TMarket.impossible (show TMarket v C rank O p t m h u g a b ρ from
    ⟨L,ha,hb,ab,⟨i,off,bid⟩,⟨j,tj,want⟩,bank,mpay,fixed,fm,up⟩)

theorem TwoLow.not_p_only (L : TwoLow v C rank O p t m h u g)
    (paid_g : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i)) :
    ∃ i, i ≠ p ∧ ∃ a ∈ O p, value v i (O i) < value v i {a,u} := by
  by_contra! only
  obtain ⟨a,b,F⟩ := L.dearest paid_g only
  obtain ⟨j,jz,want⟩ := F.arm_demand
  apply L.t_only_end F.ap F.bp F.ab F.outside F.buy jz want
    (fun x hx => F.bank x (mem_insert_of_mem hx)) F.m_bill_T (Equiv.refl I)
    (fun _ _ => rfl) rfl
  intro i _
  by_cases ip : i = p
  · simpa only [Equiv.refl_apply,ip,swapIn_self] using F.buy.le
  simp [swapIn,ip]

#print axioms TMarket.low
#print axioms TwoLow.t_only_end
#print axioms TwoLow.not_p_only
end
end EFXNPlusFive.CommonTopMenu
