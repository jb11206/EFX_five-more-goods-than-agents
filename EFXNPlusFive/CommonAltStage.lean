import EFXNPlusFive.CommonPlainStart

/-!
# The actual alternate stage from a single mounted Pose

Only t's old *price* remains when D is installed. The real occupied
receipts outside p,m,t form the stage of the overlap-free return.
The private singleton stays at p, and m remains in the old t cone.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

/-- p uses its old budget for the comparison. All other prices are
current: on the entire home cone these agree with the old budgets. -/
noncomputable def desk (v : I → G → ℝ) (O A : I → Finset G) (p i : I) : ℝ :=
  if i = p then value v i (O i) else value v i (A i)

namespace TwoLow
variable (d : TwoLow v C rank O p t m h u g)
include d

theorem alt_parts (xt : x ∈ O t) :
    Parts C (insert g ((O t).erase x)) (insert x (O p)) (O m) :=
  ((d.alternate_parts xt).back
    (fun xm => (distinct d.paid).2.2 (d.paid.unique _ _ _ xt xm))).reverse

theorem alt_size (xt : x ∈ O t) : (insert g ((O t).erase x)).card = 3 := by
  rw [card_insert_of_notMem (show g ∉ (O t).erase x from
    fun he => d.spare.free t (mem_of_mem_erase he)), card_erase_of_mem xt, d.triple]

theorem desk_stage (hm : Home v O t m)
    (pose : Pose v O p t m D (O m) A σ) (parts : Parts C D Q (O m))
    (dc : 2 ≤ D.card) (zp : A p = {z}) :
    Stage D (insert z (Q ∪ O m)) p m t A := by
  obtain ⟨pt,pm,tm⟩ := distinct d.paid
  let F := Function.update A t Q
  obtain ⟨cover,unique⟩ := pose.full d.paid parts
  have fp : F p = {z} := (Function.update_of_ne pt _ _).trans zp
  have fm : F m = O m := (Function.update_of_ne tm.symm _ _).trans (pose.home m hm)
  have ft : F t = Q := Function.update_self ..
  have outside (i : I) (io : Other p m i) (it : i ≠ t) (y : G) (hy : y ∈ A i) :
      y ∉ insert z (Q ∪ O m) := by
    have hf : y ∈ F i := by simpa only [F,Function.update_of_ne it] using hy
    intro h'
    rcases mem_insert.mp h' with he | hx
    · exact io.1 (unique _ _ _ hf (show y ∈ F p by rw [fp,he]; simp))
    rcases mem_union.mp hx with hq | hu
    · exact it (unique _ _ _ hf (show y ∈ F t by rwa [ft]))
    exact io.2 (unique _ _ _ hf (show y ∈ F m by rwa [fm]))
  refine ⟨pm,⟨pt.symm,tm⟩,?_,outside,?_,?_,?_⟩
  · intro y free
    obtain ⟨i,hi⟩ := cover y
    change y ∈ F i at hi
    have ip : i ≠ p := by
      rintro rfl
      rw [fp] at hi
      exact free (mem_insert.mpr (.inl (mem_singleton.mp hi)))
    have im : i ≠ m := by
      rintro rfl
      rw [fm] at hi
      exact free (mem_insert_of_mem (mem_union_right _ hi))
    have it : i ≠ t := by
      rintro rfl
      rw [ft] at hi
      exact free (mem_insert_of_mem (mem_union_left _ hi))
    exact ⟨i,⟨ip,im⟩,it,by simpa only [F,Function.update_of_ne it] using hi⟩
  · intro i j _ _ it jt y hy hz
    exact pose_unique d.paid pose parts it jt hy hz
  · intro i io it
    rcases (d.inside_setup hm).shape pose i it with h'|h'|h'
    · exact .inl h'
    · exact (outside i io it h (h'.symm ▸ d.at_m) (mem_insert_of_mem (mem_union_right _ d.at_m))).elim
    exact .inr h'
  let i := σ.symm p
  have hp : σ i = p := σ.apply_symm_apply p
  have hi : A i = D := pose.left hp
  have ip : i ≠ p := by
    intro he
    rw [←hi, he, zp, card_singleton] at dc
    exact (by decide : ¬ 2 ≤ 1) dc
  have im : i ≠ m := fun e => pm (hp.symm.trans ((congrArg σ e).trans (pose.frozen m hm)))
  have it : i ≠ t := fun e => pt (hp.symm.trans ((congrArg σ e).trans pose.frozen.hole))
  exact ⟨i,⟨ip,im⟩,it,hi⟩

theorem desk_cone (hm : Home v O t m)
    (pose : Pose v O p t m D (O m) A σ) (dc : 2 ≤ D.card) :
    Cone v O A (desk v O A p) p m t h u := by
  have out : ¬ Home v O t p := fun h' => (distinct d.paid).1 (d.psource.no_entry h').symm
  refine ⟨d.trial.clear,out,hm,d.topPair,?_,fun i hi _ _ => pose.home _ hi,
    fun _ hi => by simp [desk, hi.1],?_,?_⟩
  · intro i hi
    have ip : i ≠ p := fun e => out (e ▸ hi)
    simp [desk,ip,pose.home i hi]
  · intro i hi q bare
    have np : σ i ≠ p := by
      intro he
      rw [←pose.left he, bare, card_singleton] at dc
      exact (by decide : ¬ 2 ≤ 1) dc
    have no := pose.frozen.out hi.2
    have nm : σ i ≠ m := fun he => no (he.symm ▸ hm)
    exact ⟨σ i,⟨np,no⟩,(pose.aside np nm).symm.trans bare⟩
  intro X ne
  obtain ⟨i,hi,src⟩ := pose.clear X ne
  exact ⟨i,hi,fun j hj e => src j hj ⟨e.1.2,e.2.1.2,e.2.2⟩⟩

theorem alternate_six (xt : x ∈ O t) (ab : O p = {a,b}) (zc : z ∉ C) :
    Six h u z a b x := by
  have ap : a ∈ O p := by rw [ab]; simp
  have bp : b ∈ O p := by rw [ab]; simp
  have np (e : G) (ep : e ∈ O p) (r : G) (rm : r ∈ O m) : e ≠ r :=
    fun ne => (distinct d.paid).2.1 (d.paid.unique p m _ ep (ne.symm ▸ rm))
  have nt (e : G) (ep : e ∈ O p) : e ≠ x :=
    fun ne => (distinct d.paid).1 (d.paid.unique p t _ ep (ne.symm ▸ xt))
  have xm (e : G) (em : e ∈ O m) : e ≠ x :=
    fun ne => (distinct d.paid).2.2 (d.paid.unique t m _ xt (ne ▸ em))
  have zn (r : I) (ri : r ∈ ({p,t,m} : Finset I)) (e : G) (er : e ∈ O r) : z ≠ e :=
    fun ne => zc (ne.symm ▸ (d.paid.active _ ri).2 er)
  have nab : a ≠ b := by
    intro e
    have card := d.pair
    rw [ab,e,insert_eq_of_mem (mem_singleton_self _),card_singleton] at card
    contradiction
  constructor
  · simp [d.hu, (zn m (by simp) h d.at_m).symm, (np a ap h d.at_m).symm,
      (np b bp h d.at_m).symm, xm h d.at_m]
  · simp [(zn m (by simp) u d.at_u).symm, (np a ap u d.at_u).symm,
      (np b bp u d.at_u).symm, xm u d.at_u]
  · simp [zn p (by simp) a ap,zn p (by simp) b bp,zn t (by simp) x xt]
  · simp [nab,nt a ap]
  exact nt b bp

theorem alternate_core (xt : x ∈ O t) (ab : O p = {a,b}) :
    core8 (insert g ((O t).erase x)) h u a b x = C := by
  have pa := d.alt_parts xt
  ext y
  rw [pa.cover, d.topPair, ab]
  simp only [core8, mem_insert, mem_singleton]
  tauto

end TwoLow
#print axioms TwoLow.desk_stage
#print axioms TwoLow.desk_cone
#print axioms TwoLow.alternate_six
end EFXNPlusFive.CommonTopMenu
