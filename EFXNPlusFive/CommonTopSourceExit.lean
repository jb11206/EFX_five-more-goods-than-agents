import EFXNPlusFive.CommonTopTrigger

/-! A high pool either directly takes a newly padded singleton or
the singleton is dear enough to go to the hole after a strict path.
There is no licence to count its old or future label twice. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {s d : I} {Q J : Finset G} {q y w l : G}

omit [Fintype G] in
theorem bare_pad_count (full : ∀ z, count (Function.update A t (insert y Q)) z = 1)
    (old : A s = {q}) (st : s ≠ t) (qy : q ≠ y) (fresh : y ∉ Q) (z : G) :
    count (Function.update (Function.update A t Q) s {q,y}) z = 1 := by
  have h1 := count_up A t (insert y Q) z
  rw [full,mark_insert fresh] at h1
  have h2 := count_up A t Q z
  have h3 := count_up (Function.update A t Q) s {q,y} z
  rw [Function.update_of_ne st,old,mark_one,mark_two qy] at h3
  omega

omit [Fintype G] [Fintype I] [DecidableEq I] in
theorem Trident.bound (nn : ∀ i g, 0 ≤ v i g) {U : Finset G}
    (K : Trident C A t d e r P H Q)
    (hd : d ≠ t → Heads v t P (value v t U))
    (he : e ≠ t → Heads v t H (value v t U))
    (hr : r ≠ t → Heads v t Q (value v t U))
    (j : I) (jt : j ≠ t) : Heads v t (A j) (value v t U) := by
  by_cases jd : j = d
  · subst j;rw [K.left];exact hd jt
  by_cases je : j = e
  · subst j;rw [K.middle];exact he jt
  by_cases jr : j = r
  · subst j;rw [K.right];exact hr jt
  obtain ⟨x,_,eq⟩ := K.other j jt jd je jr
  rw [eq];exact bare_heads (sum_nonneg fun y _ => nn t y)

omit [Fintype I] in
theorem Trident.hole (nn : ∀ i g, 0 ≤ v i g)
    (K : Trident C A t d e r P H Q)
    (T : Terminal v A t)
    (hd : d ≠ t → Heads v t P (value v t (A t)))
    (he : e ≠ t → Heads v t H (value v t (A t)))
    (hr : r ≠ t → Heads v t Q (value v t (A t))) :
    ∃ f, IsEFX v f := by
  apply exists_efx_of_bundles v A T.cover T.unique
  intro i j
  by_cases it : i = t
  · subst i
    by_cases jt : j = t
    · subst j;exact fun y _ => mono_value nn t (erase_subset _ _)
    exact K.bound nn hd he hr j jt
  exact T.seats i it j

namespace Pose
variable (D : Pose v O p t m P H A σ)
include D

theorem pad_small (nn : ∀ i g, 0 ≤ v i g)
    (U : PaidThree v C {p,t,m} O)
    (S : Parts C P (insert y Q) H) (fresh : y ∉ Q)
    (payP : Early.Guarded v O P) (payH : Early.Guarded v O H) (payQ : Early.Guarded v A Q)
    (src : OuterSource v O t A s) (np : σ s ≠ p) (nm : σ s ≠ m)
    (old : A s = {q}) (outside : q ∉ C)
    (cost : v t q ≤ value v t Q) (costY : v t y ≤ value v t Q)
    (tp : Heads v t P (value v t Q)) (th : Heads v t H (value v t Q)) :
    ∃ f, IsEFX v f := by
  obtain ⟨cov,uniq⟩ := D.full U S
  have yc := S.core_middle (mem_insert_self _ _)
  have qy : q ≠ y := fun e => outside (e ▸ yc)
  have st : s ≠ t := fun e => src.1 (e ▸ (.refl : Home v O t t))
  have all := bare_pad_count (counted cov uniq) old st qy fresh
  let Z := Function.update (Function.update A t Q) s ({q,y} : Finset G)
  have ts : Z t = Q := by simp [Z,st.symm]
  have ss : Z s = {q,y} := by simp [Z]
  have same (i : I) (is' : i ≠ s) (it : i ≠ t) : Z i = A i := by simp [Z,is',it]
  have rise (i) (it : i ≠ t) : value v i (A i) ≤ value v i (Z i) := by
    by_cases is' : i = s
    · subst i;rw [ss,old]
      exact mono_value nn s (by simp)
    rw [same i is' it]
  have head := D.trident U Q
  have cap := D.aside_whole src np nm
  apply Quartet.finish v Z all
  intro i j x hx
  change x ∈ Z j at hx
  by_cases it : i = t
  · subst i;rw [ts]
    by_cases js : j = s
    · rw [js,ss] at hx ⊢;exact pair_heads nn cost costY x hx
    have eq : Z j = Function.update A t Q j := Function.update_of_ne js _ _
    rw [eq] at hx ⊢
    by_cases jt : j = t
    · rw [jt,Function.update_self]; exact mono_value nn _ (erase_subset _ _)
    exact head.bound nn (fun _ => tp) (fun ne => (ne rfl).elim) (fun _ => th) j jt x hx
  apply le_trans _ (rise i it)
  by_cases js : j = s
  · rw [js,ss] at hx ⊢
    exact pair_heads nn ((atom_le nn _ (show q ∈ A s by rw [old];simp)).trans (cap i))
      ((U.paid i y yc).trans (D.rise i)) x hx
  by_cases jt : j = t
  · rw [jt,ts] at hx ⊢;exact payQ i x hx
  rw [same _ js jt] at hx ⊢
  exact (D.old_heads U payP payH j jt i x hx).trans (D.rise i)

end Pose

namespace Departure
variable (D : Departure v C O p t m h u g z x y J A σ)
include D

theorem no_bare_path (F : FiveLow v C rank O p t m h u g) (ha : a ∈ O p)
    (src : OuterSource v O t A s) (np : σ s ≠ p) (nm : σ s ≠ m)
    (path : Walk (Away v O t A) s k) (bid : value v k (A k) < value v k {a,y}) : False := by
  have U := F.toTwoLow.paid
  obtain ⟨q,nc,eq⟩ := D.state.aside_mem U src.1 np nm
  obtain ⟨pj,tj⟩ := D.heads F
  have hh := Heads.raise (F.h_head D.xu) F.high
  by_cases small : v t q ≤ value v t (O p)
  · have pay : Early.Guarded v A (O p) :=
      guard_up (fun i => U.efx i p) D.state.rise
    exact F.trial.no (D.state.pad_small F.trial.nn U D.physical D.fresh
      pj (F.h_guard D.xu) pay src np nm eq nc small
      ((F.highest.best t y D.yc).trans F.high) tj hh)
  obtain ⟨b,ab,pp⟩ := split_pair F.pair ha
  have hb : b ∈ O p := by rw [pp];simp
  have fresh : b ∉ ({a,y} : Finset G) := by simp [ab.symm,D.ne hb]
  have S : Parts C J (insert b {a,y}) {h,x} := by
    rw [show insert b ({a,y} : Finset G) = insert y (O p) by
      rw [pp]; ext l;simp only [mem_insert,mem_singleton];tauto]
    exact D.physical
  have ac := (U.active p (by simp)).2 ha
  obtain ⟨B,sc⟩ := give D.state.clear path (away_forward src.1 path) bid
  obtain ⟨q',d,e,r,eq',_,term,tri,_⟩ := D.state.bare_terminal
    F.trial.nn U S fresh pj (F.h_guard D.xu) (F.toTwoLow.pair_guarded ac D.yc) src np nm sc
  have same : q = q' := singleton_inj.mp (eq.symm.trans eq')
  have charge : value v t (O p) ≤ value v t (Function.update B t {q',b} t) := by
    rw [Function.update_self]
    exact (le_of_not_ge small).trans (atom_le F.trial.nn _ (by simp [same]))
  exact F.trial.no (tri.hole F.trial.nn term (fun _ => Heads.raise tj charge)
    (fun _ => Heads.raise hh charge)
    (fun _ => Heads.raise (F.toTwoLow.at_high ac D.yc t) (F.high.trans charge)))

/-- [942] §2. Every source path to a mixed claimant starts at the
actual J holder. Thus once a mixed price fails, J is paid as a whole. -/
theorem sole_source (F : FiveLow v C rank O p t m h u g) (ha : a ∈ O p)
    (src : OuterSource v O t A s) (path : Walk (Away v O t A) s k)
    (bid : value v k (A k) < value v k {a,y}) : σ s = p := by
  by_contra np
  by_cases sm : σ s = m
  · exact D.no_h_path F ha src sm path bid
  exact D.no_bare_path F ha src np sm path bid

theorem serve (F : FiveLow v C rank O p t m h u g) (ha : a ∈ O p)
    (bad : ¬ Whole v A {a,y}) :
    Whole v A J ∧ ∃ B τ, Pose v O p t m {a,y} {h,x} B τ ∧ Rise v A B := by
  obtain ⟨s,k,B,src,path,bid,step⟩ := launch D.state.clear
    ((D.home_mixed F ha).at_home D.state.home) bad
  have sp := D.sole_source F ha src path bid
  obtain ⟨τ,ready⟩ := D.state.shift_left sp step
  exact ⟨D.jhome.source D.state.home src (D.state.left sp),B,τ,ready,step.better.rise⟩

end Departure

#print axioms Pose.pad_small
#print axioms Departure.sole_source
#print axioms Departure.serve

end
end EFXNPlusFive.CommonTopMenu
