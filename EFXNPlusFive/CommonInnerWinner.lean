import EFXNPlusFive.CommonInnerPrivate

/-! The two centre-price cases of [1459] converge to an actual mixed
winner that pays h+g throughout L. The high winner either returns
through an actual bare source or seats all E heads and completes. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G} {p t m i : I}
  {rank : I → ℕ} {h u g x : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem mixed_winner (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (guard : HomeMixed v O p t u) (hm : Home v O t m) :
    ∃ c ∈ O p, ∃ σ,
      Pose v O p t m {c,u} (O m) (seated O p {c,u} σ) σ ∧
      (∀ j, ¬ Home v O t j → value v j {h,g} ≤ value v j (seated O p {c,u} σ j)) ∧
      σ p ≠ p ∧
      (∀ k, k ≠ p → value v k (O (σ p)) ≤ value v k (O k)) := by
  classical
  let E := insert u (O p)
  let cap := Heads v m E (value v m {h,g})
  let legal (P : Finset G) := (∃ c ∈ O p, P = {c,u}) ∨ ¬ cap ∧ P = {h,g}
  obtain ⟨P,σ,chosen⟩ := s.chosen_mixed hx bid guard (¬ cap)
  let A := fun i => seated O p P σ i
  have pose : Pose v O p t m P (O m) A σ := chosen_to_pose s chosen
  have best (Q W τ) (put : Pose v O p t m Q (O m) W τ) (yes : legal Q) :
      ¬ (Rise v A W ∧ ∃ j, value v j (A j) < value v j (W j)) := by
    intro pair
    have distinctQ := s.market_ticket_new (yes.imp_right And.right)
    have mount := put.to_mount s.paid distinctQ yes
    obtain ⟨weak,strict⟩ := pair
    rw [put.seated_eq] at weak strict
    exact chosen.forbid mount (fun i _ => weak i) strict
  have tLow := (s.mixed_low_inside hx bid guard).2.le
  have pout : ¬ Home v O t p := fun path =>
    (distinct s.paid).1 (s.psource.no_entry path).symm
  have capAt (Q : Finset G) (yes : legal Q) (j : I)
      (out : ¬ Home v O t j) (want : value v j (A j) < value v j Q) :
      ∃ r z, OuterSource v O t A r ∧ Walk (Away v O t A) r j ∧
        A r = {z} ∧ z ∉ C := by
    obtain ⟨r,src,path⟩ := pose.clear.source out
    obtain ⟨W,step⟩ := give pose.clear path out want
    have nr : σ r ≠ p := fun eq => pose.at_inner_max (fun Q _ => legal Q)
      (fun Q W τ po ok => best Q W τ po ok) eq step yes
    have nm : σ r ≠ m := fun eq => pose.frozen.out src.1 (eq.symm ▸ hm)
    obtain ⟨z,zc,eq⟩ := pose.aside_mem s.paid src.1 nr nm
    exact ⟨r,z,src,path,eq,zc⟩
  rcases (show legal P from chosen.ok) with ⟨c,cp,rfl⟩|⟨notCap,rfl⟩
  · obtain ⟨e,er⟩ := card_eq_one.mp (show ((O p).erase c).card = 1 by
      rw [card_erase_of_mem cp,s.pair])
    have pe : O p = {c,e} := by rw [← er,insert_erase cp]
    have ce : c ≠ e := fun eq => notMem_erase c (O p) (by rw [er];exact mem_singleton.mpr eq)
    have ep : e ∈ O p := by rw [pe]; simp
    have other : legal {e,u} := Or.inl ⟨e,ep,rfl⟩
    have paid (j : I) (out : ¬ Home v O t j) : value v j {h,g} ≤ value v j (A j) := by
      by_cases hCap : cap
      · apply s.mixed_cap_market_paid pose pe ce hm guard tLow hCap
          (fun P _ => legal P) (fun Q W τ po ok => best Q W τ po ok) (fun _ => other) j out
      apply le_of_not_gt
      intro want
      obtain ⟨r,z,src,path,bare,zc⟩ := capAt {h,g} (Or.inr ⟨hCap,rfl⟩) j out want
      exact s.no_bare_high_sale pose pe ce hm src bare zc tLow (Or.inr rfl) path out want
    obtain ⟨_,io,_,hi⟩ := s.pair_location hx bid
    have ip : i ≠ p := fun eq => not_lt_of_ge (s.no_p_g hx) (eq ▸ bid)
    have move : σ i ≠ i := by
      intro eq
      have off : σ i ≠ p := fun e => ip (eq.symm.trans e)
      have same : A i = O i := by
        change seated O p {c,u} σ i = O i
        rw [seated_off off,eq]
      exact not_lt_of_ge (same ▸ (paid i io)) hi
    have pos := (chosen.chain s.trial.clear ip move).1
    have origin (j : I) (out : ¬ Home v O t j) : Home v O p j := by
      rcases s.origins j with h|h|h
      · exact h
      · exact (out h).elim
      exact (out (hm.trans h)).elim
    exact ⟨c,cp,σ,pose,paid,pos,
      fun k kp => chosen.private_first s.trial.clear pout
        (fun i j out path inHome => out (inHome.trans path)) origin pos k kp⟩
  exfalso
  apply s.trial.no
  have failure : ¬ Heads v m E (value v m {h,g}) := notCap
  unfold Heads at failure
  push Not at failure
  obtain ⟨w,we,expensive⟩ := failure
  let Q := E.erase w
  have once : E.card = 3 := by
    change (insert u (O p)).card = 3
    have free : u ∉ O p := fun yes => (distinct s.paid).2.1
      (s.paid.unique p m u yes (by rw [s.topPair]; simp))
    rw [card_insert_of_notMem free,s.pair]
  have two : Q.card = 2 := by change (E.erase w).card = 2; rw [card_erase_of_mem we,once]
  have high : v m h ≤ value v m Q :=
    (atom_le s.trial.nn _ (show h ∈ ({h,g} : Finset G) by simp)).trans expensive.le
  apply s.high_winner_finish pose hm guard ?_ tLow
  · exact high.trans (mono_value s.trial.nn _ (erase_subset w E))
  intro j out c cp
  apply le_of_not_gt
  intro want
  obtain ⟨r,z,src,path,bare,zc⟩ := capAt {c,u} (Or.inl ⟨c,cp,rfl⟩) j out want
  exact s.high_winner_no_bare pose hm src bare zc tLow (erase_subset w E) two high cp path out want

/-- The actual private first singleton at p is strictly dearer at m
than h+g, or its inexpensive direct padding would complete. -/
theorem mixed_private_sponsor (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (guard : HomeMixed v O p t u) (hm : Home v O t m) :
    ∃ c e z σ, O p = {c,e} ∧ c ≠ e ∧ z ∉ C ∧
      Pose v O p t m {c,u} (O m) (seated O p {c,u} σ) σ ∧
      seated O p {c,u} σ p = {z} ∧
      (∀ k, k ≠ p → v k z ≤ value v k (O k)) ∧
      (∀ j, ¬ Home v O t j → value v j {h,g} ≤ value v j (seated O p {c,u} σ j)) ∧
      value v m {h,g} < v m z := by
  obtain ⟨c,cp,σ,pose,paid,pos,privatePrice⟩ := s.mixed_winner hx bid guard hm
  have pout : ¬ Home v O t p := fun path =>
    (distinct s.paid).1 (s.psource.no_entry path).symm
  have nm : σ p ≠ m := fun eq => pose.frozen.out pout (eq.symm ▸ hm)
  obtain ⟨z,zc,bare⟩ := pose.aside_mem s.paid pout pos nm
  have oldBare : O (σ p) = {z} := (pose.aside pos nm).symm.trans bare
  have zPrice (k : I) (kp : k ≠ p) : v k z ≤ value v k (O k) := by
    simpa only [oldBare,value,sum_singleton] using privatePrice k kp
  obtain ⟨e,er⟩ := card_eq_one.mp (show ((O p).erase c).card = 1 by
    rw [card_erase_of_mem cp,s.pair])
  have pe : O p = {c,e} := by rw [← er,insert_erase cp]
  have ce : c ≠ e := fun eq => notMem_erase c (O p) (by rw [er];exact mem_singleton.mpr eq)
  refine ⟨c,e,z,σ,pe,ce,zc,pose,bare,zPrice,paid,?_⟩
  apply lt_of_not_ge
  intro small
  apply s.trial.no
  have src : OuterSource v O t (seated O p {c,u} σ) p := by
    refine ⟨pout,?_⟩
    intro k _
    by_cases kp : k = p
    · subst k; exact le_rfl
    rw [bare]
    simpa only [value,sum_singleton] using (zPrice k kp).trans (pose.rise k)
  have tLow := (s.mixed_low_inside hx bid guard).2.le
  obtain ⟨lc,rc,ec,x2,r2,lr,lt,rt,el,er,et,part⟩ :=
    s.paid_sale_stock pe ce (a:=g) (b:=e) (Or.inr ⟨rfl,rfl⟩)
  exact s.keep_with_inventory pose hm src bare zc tLow
    (atom_le s.trial.nn _ (by simp)) small lc rc x2 r2 lr lt rt ec el er et part

end TwoLow
#print axioms TwoLow.mixed_winner
#print axioms TwoLow.mixed_private_sponsor
end EFXNPlusFive.CommonTopMenu
