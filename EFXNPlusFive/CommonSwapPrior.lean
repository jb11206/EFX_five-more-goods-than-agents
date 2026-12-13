import EFXNPlusFive.CommonSwapChoice

/-!
# A genuine earlier disjoint pair and the common terminal prices

The complementary triple contains an actually funded earlier pair.
That earlier assignment kept all exterior singleton labels, and bought
every head of the new triple. At p the terminal search is restricted
to the old exterior; failure to reach the installed triple would force
the earlier pair holder to have been a singleton holder there.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

structure SwapPrior (v : I → G → ℝ) (C P Q : Finset G) (h : G)
    (O : I → Finset G) (t : I) (V : I → Finset G) : Prop where
  earlier : Prior v C P h O t V
  active : ∃ k, ¬ Home v O t k ∧ (V k).card = 2 ∧ V k ⊆ Q

theorem SwapPrior.seed (a' : SwapPrior v C P Q h O t V) (nn : ∀ i x, 0 ≤ v i x) :
    ∃ i, v i h ≤ value v i Q ∧ Heads v i P (value v i Q) := by
  obtain ⟨k,out,_,sub⟩ := a'.active
  have pay := mono_value nn k sub
  exact ⟨k,(a'.earlier.cap _ out).trans pay, Heads.raise (a'.earlier.paid _ out) pay⟩

theorem PlainTest.swap_low (test : PlainTest v C O p t h P Q A)
    (nn : ∀ i x, 0 ≤ v i x) (out : ¬ Home v O t p) (parts : Parts C P Q M)
    (hist : SwapPrior v C P Q h O t V) :
    value v p P < v p h ∧ value v p Q < v p h := by
  let L := fun i => ¬ Home v O t i
  obtain ⟨X,reach⟩ := create (Can v h P A p) L p out test.seats test.no
  have comp : Comparison v h C P A p L X L V := by
    refine ⟨nn,reach,test.unique,fun _ h' => h',fun i hi _ => reach.region _ hi,
      ?_,hist.earlier.cap,.inl hist.earlier.paid⟩
    intro j hj notC
    have jp : j ≠ p := fun e => notC (by rw [e,test.pool];exact parts.core_middle)
    rcases test.side j (reach.region _ hj) jp with eq|⟨k,y,ko,yc,vy,oy⟩
    · exact (notC (by rw [eq];exact parts.swap.core_middle)).elim
    obtain ⟨l,lo,vl⟩ := hist.earlier.bare k ko y yc oy
    exact ⟨l,y,lo,by rw [vy];simp,yc,vl⟩
  have touch : ∃ i ∈ X, A i = P := by
    by_contra missed
    have one : ¬ Two A C X := by
      have root (i : I) (hi : i ∈ X) (core : A i ⊆ C) : i = p := by
        by_contra ne
        rcases test.side i (reach.region _ hi) ne with eq|⟨_,y,_,yc,vy,_⟩
        · exact missed ⟨i,hi,eq⟩
        exact yc (core (by rw [vy];simp))
      rintro ⟨i,hi,j,hj,ne,ic,jc⟩
      exact ne ((root i hi ic).trans (root j hj jc).symm)
    obtain ⟨k,off,two,sub⟩ := hist.active
    have reached := comp.enter off reach.start (by rw [test.pool]; exact mono_value nn _ sub)
    obtain ⟨l,_,y,_,_,bare⟩ := comp.exhaust one k (mem_erase.mpr ⟨reached.2,reached.1⟩)
    rw [bare,card_singleton] at two
    contradiction
  obtain ⟨i,hi,eq⟩ := touch
  constructor
  · apply lt_of_not_ge
    intro high
    exact (reach.pull nn out hi (by rwa [eq]) (.inr ⟨i,hi,eq⟩)).2 rfl
  apply lt_of_not_ge
  intro high
  exact (reach.pull nn out reach.start (by rwa [test.pool]) (.inr ⟨i,hi,eq⟩)).2 rfl

namespace TwoLow
variable (d : TwoLow v C rank O p t m h u g)
include d

theorem swap_prior (hm : Home v O t m)
    (parts : Parts C P Q (O m)) (pc : P.card = 3) (qc : Q.card = 3)
    (pose : Pose v O p t m K (O m) V τ) (kc : K.card = 2)
    (sub : K ⊆ Q) (guard : Early.Guarded v V P) :
    SwapPrior v C P Q h O t V := by
  have lt : K ⊂ Q := (ssubset_iff_of_subset sub).mpr (by
    by_contra! he
    have n := card_le_card (show Q ⊆ K from fun _ h' => he _ h')
    rw [qc,kc] at n; contradiction)
  obtain ⟨x,xq,xk⟩ := not_subset.mp lt.2
  have eq : Q = insert x K := (eq_of_subset_of_card_le (insert_subset xq sub)
    (by rw [card_insert_of_notMem xk,kc,qc])).symm
  have split := parts.complement eq xk
  have xp : x ∉ P := fun e => parts.pt _ e xq
  have base := d.inside_setup hm
  have stock := base.stock split kc.ge (ssubset_insert xp)
    (by rw [pc];decide) (mem_insert_self _ _) xp
  have earlier := base.prior pose stock kc guard
  have off : ¬ Home v O t (τ.symm p) := by
    intro he
    have e' := (τ.apply_symm_apply p).symm.trans (pose.frozen _ he)
    exact (distinct d.paid).1 (d.psource.no_entry (e'.symm ▸ he)).symm
  have held := pose.left (τ.apply_symm_apply p)
  exact ⟨earlier,τ.symm p,off,by rwa [held],by rwa [held]⟩

theorem swap_low (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (pose : Pose v O p t m P (O m) A σ) (parts : Parts C P Q (O m))
    (pc : P.card = 3) (zp : A p = {z}) (cap : v m h ≤ v m z)
    (payP : Early.Guarded v A P) (payQ : Early.Guarded v A Q)
    (hist : SwapPrior v C P Q h O t V) :
    ∀ i, Home v O t i ∨ i = p → value v i P < v i h ∧ value v i Q < v i h := by
  have low := (d.inside_setup hm).full_low pose parts payP payQ
    (hist.seed d.trial.nn) (.inr ⟨_,hist.earlier⟩)
  intro i hi
  rcases hi with ti|rfl
  · exact low _ ti
  obtain ⟨_,test⟩ := d.plain_test hm bad pose parts (Subset.refl _) (by rw [pc];decide)
    zp cap payP payQ low
  exact test.swap_low d.trial.nn
    (fun tp => (distinct d.paid).1 (d.psource.no_entry tp).symm) parts hist

end TwoLow
#print axioms TwoLow.swap_low
#print axioms TwoLow.swap_prior
end EFXNPlusFive.CommonTopMenu
