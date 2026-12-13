import EFXNPlusFive.CommonBRestricted
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d : G} {Y : Finset I}


namespace BWinner
variable (s : BWinner v C rank O p t m k h u g a b z y A σ)
include s

theorem upgrade (bank : BBoard v C (insert h (insert g ((O t).erase y))) A B p m Y z)
    (same : ∀ i, ¬ Home v O t i → B i = A i)
    (pay : Early.Guarded v A D) :
    ∃ W, Rack v (fun i => v i h) D p m (insert z (insert g (O t))) W ∧
      (∀ i, Other p m i → value v i (B i) ≤ value v i (W i)) ∧
      (∀ i, Zone v O p t m i → i ≠ σ.symm p → W i = A i) := by
  classical
  let l := σ.symm p
  have edge : B l = {a,y} := (same l s.seat.1).trans (s.pose.left (σ.apply_symm_apply p))
  let W := switched B (Equiv.refl I) l {h,a}
  have grow (i : I) (_ : Other p m i) : value v i (B i) ≤ value v i (W i) := by
    by_cases eq : i = l
    · subst i
      simp only [W,switched,Equiv.refl_apply,ite_true,edge]
      rw [pair_comm a y]
      exact major_pair s.trial.nn s.ah.symm (s.highest.best l _ (s.tc s.yt))
    simp [W,switched,eq]
  refine ⟨W,?_,grow,fun i outside ne => by
    simpa [W,switched,show i ≠ l from ne] using same i outside.1⟩
  apply (bank.rack s.highest pay).switch (r:=l) s.seat.2 (Equiv.refl I) rfl rfl {h,a}
    (insert z (insert g (O t))) _ _ _ grow
  · intro e
    rw [edge]
    simp only [mem_insert,mem_singleton,mem_erase]
    by_cases eq : e = y
    · subst e; simp [s.yt]
    tauto
  · intro e he hit
    have core : e ∈ C := (show ({h,a} : Finset G) ⊆ C from
      by simp [insert_subset,s.highest.label,s.ac]) he
    have hot := (mem_insert.mp hit).resolve_left (fun e' => s.zc (e' ▸ core))
    rcases mem_insert.mp he with rfl|e'
    · exact s.hfree hot
    rw [mem_singleton.mp e'] at hot
    exact (mem_insert.mp hot).elim s.ga.symm s.at'
  exact Or.inr (Or.inr ⟨h,a,rfl,fun _ => le_rfl,fun i => s.highest.best i _ s.ac⟩)

theorem send_outside (xt : x ∈ O t) (hr : Zone v O p t m r) (hj : Zone v O p t m j)
    (claim : value v j (A j) < value v j (insert g ((O t).erase x)))
    (path : Walk (OnSide (Zone v O p t m) (Arc v A)) r j)
    (agree : ∀ i, Zone v O p t m i → i ≠ σ.symm p → W i = A i) :
    ∃ τ, Delivery v W p m r j τ (insert g ((O t).erase x)) := by
  obtain ⟨τ,rt⟩ := route s.clear path
  have safe (i) (inside : Zone v O p t m i)
      (f : Walk (OnSide (Zone v O p t m) (Arc v A)) i j) : W i = A i :=
    agree i inside (fun eq => s.forbidden xt hj claim (eq ▸ f))
  refine ⟨τ,?_,?_,rt.endslot,?_,?_⟩
  · by_contra moved
    exact (OnSide.forward (rt.along _ moved).1 hr).2.1 rfl
  · by_contra moved
    exact (OnSide.forward (rt.along _ moved).1 hr).2.2 rfl
  · intro i _ ij
    rcases rt.loose i ij with eq|edge
    · rw [eq]
    have moved : τ i ≠ i := fun e => by
      have arc := edge.2.2
      rw [e] at arc
      exact (lt_irrefl _ arc)
    have suffix : Walk (OnSide (Zone v O p t m) (Arc v A)) (τ i) j := by
      by_cases fix : τ (τ i) = τ i
      · exact (moved (τ.injective fix)).elim
      exact (rt.along _ fix).2
    rw [safe i edge.1 (rt.along _ moved).2,safe _ edge.2.1 suffix]
    exact le_of_lt edge.2.2
  rw [safe j hj .refl]
  exact claim.le

theorem outside_return (xt : x ∈ O t) (hr : Zone v O p t m r) (hj : Zone v O p t m j)
    (claim : value v j (A j) < value v j (insert g ((O t).erase x)))
    (path : Walk (OnSide (Zone v O p t m) (Arc v A)) r j)
    (bare : A r = {q}) (qC : q ∉ C) (origin : O (σ r) = {q})
    (src : ∀ i, Zone v O p t m i → value v i (A r) ≤ value v i (A i)) : False := by
  classical
  obtain ⟨B,Y,bank,same⟩ := s.board
  have qb : B r = {q} := (same r hr.1).trans bare
  have qpaid (i : I) (io : Other p m i) : v i q ≤ value v i (B i) := by
    by_cases ih : Home v O t i
    · have no := s.pose.frozen.out hr.1
      have old : value v i (O (σ r)) ≤ value v i (O i) :=
        le_of_not_gt (fun ed => no (ih.tail ed))
      simpa only [origin,value,sum_singleton] using
        old.trans ((s.pose.rise i).trans (bank.held i io))
    rw [same i ih]
    simpa only [bare,value,sum_singleton] using src i ⟨ih,io.1,io.2⟩
  have qz : q ≠ z := fun e =>
    disjoint_left.mp (bank.seat r hr.2) (show q ∈ B r by simp [qb]) (mem_insert.mpr (Or.inl e))
  have zx : z ≠ x := fun e => s.zc (e.symm ▸ s.tc xt)
  have qx : q ≠ x := fun e => qC (e.symm ▸ s.tc xt)
  have price := s.prepad bank hr.2 qb qC qpaid
  obtain ⟨W,R,gain,agree⟩ := s.upgrade bank same (s.current_guard xt)
  obtain ⟨τ,delivery⟩ := s.send_outside xt hr hj claim path agree
  have release : W r = {q} :=
    (agree r hr (fun e => s.forbidden xt hj claim (e ▸ path))).trans bare
  let D := insert g ((O t).erase x)
  have part (e : G) : (e ∈ insert z (insert g (O t)) ∨ e ∈ W r) ↔
      (e ∈ ({q,x,z} : Finset G) ∨ e ∈ D) := by
    rw [release]
    simp only [D,mem_insert,mem_singleton,mem_erase]
    by_cases eq : e = x
    · subst e; simp [xt]
    tauto
  have dis (e : G) (he : e ∈ D) : e ∉ ({q,x,z} : Finset G) := by
    have core := s.free_sub xt he
    have ex : e ≠ x := by
      intro eq
      subst e
      exact (mem_insert.mp he).elim (fun eq => s.gt (eq ▸ xt)) (fun f => (mem_erase.mp f).1 rfl)
    simp [ex,show e ≠ q from fun eq => qC (eq ▸ core),show e ≠ z from fun eq => s.zc (eq ▸ core)]
  have R' := R.deliver hr.2 delivery part dis (Or.inl rfl)
  have qval (i) (io : Other p m i) := ((qpaid i io).trans (gain i io)).trans (delivery.gain i io)
  have zval (i) (io : Other p m i) :=
    ((bank.bank i io z (mem_insert_self _ _)).trans (gain i io)).trans (delivery.gain i io)
  have ph : Pays v (fun i => v i h) D p (v p h) := ⟨le_rfl,s.guardAtP xt⟩
  have mz : Pays v (fun i => v i h) D m (v m z) := ⟨s.mh,s.guardM xt⟩
  have cap (i : I) := s.highest.best i _ (s.tc xt)
  apply s.trial.no
  by_cases mq : v m q ≤ v m z
  · exact singleton_and_pad s.trial.nn R'.flip qz.symm zx cap mz (ph.mono (price mq)) mq
      (fun i io => qval i io.symm)
  by_cases pq : v p q ≤ v p z
  · exact singleton_and_pad s.trial.nn R' qz.symm zx cap (ph.mono s.ph)
      (mz.mono (lt_of_not_ge mq).le) pq qval
  have perm : ({q,x,z} : Finset G) = {z,x,q} := by
    ext e
    simp only [mem_insert,mem_singleton]
    tauto
  rw [perm] at R'
  exact singleton_and_pad s.trial.nn R' qz qx cap
    (ph.mono (s.ph.trans (lt_of_not_ge pq).le)) mz (lt_of_not_ge pq).le zval

theorem all_alts (xt : x ∈ O t) : Whole v A (insert g ((O t).erase x)) := by
  intro j
  by_cases h1 : Home v O t j
  · exact (s.rpaid j h1 x xt).trans (s.pose.rise j)
  by_cases h2 : j = p
  · subst j
    exact ((mono_value s.trial.nn p (s.piece xt)).trans s.low.le).trans
      ((s.paid.paid p h s.highest.label).trans (s.pose.rise p))
  have hj : Zone v O p t m j := ⟨h1,h2,fun e => h1 (e.symm ▸ s.hm)⟩
  apply le_of_not_gt
  intro claim
  obtain ⟨r,source,path⟩ := source_path s.clear j
  have hr := OnSide.backward path hj
  have left : σ r ≠ p := fun e => s.forbidden xt hj claim ((σ.eq_symm_apply.mpr e) ▸ path)
  have mr : σ r ≠ m := fun e => s.pose.frozen.out hr.1 (e.symm ▸ s.hm)
  obtain ⟨q,qc,eq⟩ := s.pose.aside_mem s.paid hr.1 left mr
  exact s.outside_return xt hr hj claim path eq qc ((s.pose.aside left mr).symm.trans eq)
    (fun i hi => le_of_not_gt (fun e => source i ⟨hi,hr,e⟩))

end BWinner
#print axioms BWinner.all_alts
end EFXNPlusFive.CommonTopMenu
