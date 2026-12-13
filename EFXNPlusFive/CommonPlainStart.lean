import EFXNPlusFive.CommonMustActive

/-! The finite pair selector for the retained-M plain case. Every chosen
pair is physically mounted. We retain a real old exterior buyer of its
complement; the buyer need not strictly prefer it. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

structure PlainPair (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (L : (I → Finset G) → Prop)
    (P Q : Finset G) (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  pose : Pose v O p t m P (O m) A σ
  parts : Parts C P Q (O m)
  pair : P.card = 2
  seed : ∃ j, ¬ Home v O t j ∧ value v j (O j) ≤ value v j Q
  keep : L A
  opt : ∀ D N B τ, Pose v O p t m D (O m) B τ → Parts C D N (O m) → D.card = 2 →
    (∃ j, ¬ Home v O t j ∧ value v j (O j) ≤ value v j N) → L B →
    ¬ (Rise v A B ∧ ∃ i, value v i (A i) < value v i (B i))

/-- A constraint such as retention of the private first label is allowed
only with an actual proof of its stability under discharge of the current
core ticket. -/
def Preserved (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (L : (I → Finset G) → Prop) : Prop :=
  ∀ ⦃P Q A σ r B K⦄, Pose v O p t m P (O m) A σ → Parts C P Q (O m) →
    2 ≤ P.card → L A → σ r = p → Slide v O t A B r K → L B

theorem plain_choose (L : (I → Finset G) → Prop) (pose : Pose v O p t m P (O m) A σ)
    (parts : Parts C P Q (O m)) (pc : P.card = 2)
    (seed : ∃ j, ¬ Home v O t j ∧ value v j (O j) ≤ value v j Q) (keep : L A) :
    ∃ D N B τ, PlainPair v C O p t m L D N B τ := by
  let legal (D : Finset G) (V : I → Finset G) :=
    L V ∧ D.card = 2 ∧ ∃ N, Parts C D N (O m) ∧
      ∃ j, ¬ Home v O t j ∧ value v j (O j) ≤ value v j N
  obtain ⟨D,B,τ,picked,⟨lb,dc,N,split,saw⟩,opt⟩ :=
    choose_inner legal ⟨P,A,σ,pose,keep,pc,Q,parts,seed⟩
  exact ⟨D,N,B,τ,picked,split,dc,saw,lb,fun J K W ρ po pa jc start lw =>
    opt J W ρ po ⟨lw,jc,K,pa,start⟩⟩

theorem Parts.discharge (parts : Parts C P Q M) (sub : K ⊆ Q) :
    Parts C K (P ∪ (Q \ K)) M := by
  refine ⟨?_,?_,fun x xk => parts.th x (sub xk),?_⟩
  · intro x
    rw [parts.cover,mem_union,mem_sdiff]
    have : x ∈ K → x ∈ Q := fun h' => sub h'
    tauto
  · intro x xk hx
    exact (mem_union.mp hx).elim (fun xp => parts.pt x xp (sub xk))
      (fun rem => (mem_sdiff.mp rem).2 xk)
  intro x hx
  exact (mem_union.mp hx).elim (parts.ph x) (fun rem => parts.th x (mem_sdiff.mp rem).1)

theorem Parts.complement (parts : Parts C P Q M) (exactK : Q = insert x K)
    (xk : x ∉ K) : Parts C K (insert x P) M := by
  rw [exactK] at parts
  exact parts.back xk

theorem pose_unique (paid : PaidThree v C {p,t,m} O)
    (pose : Pose v O p t m P (O m) A σ) (parts : Parts C P Q (O m))
    (it : i ≠ t) (jt : j ≠ t) (xi : x ∈ A i) (xj : x ∈ A j) : i = j := by
  obtain ⟨_,unique⟩ := pose.full paid parts
  exact unique i j x (by rwa [Function.update_of_ne it]) (by rwa [Function.update_of_ne jt])

theorem hold_private (paid : PaidThree v C {p,t,m} O)
    (quiet : ∀ k, k ≠ p → v k z ≤ value v k (O k)) :
    Preserved v C O p t m (fun A => A p = {z}) := by
  intro P Q A σ r B K pose parts pc old slot act
  have pr : p ≠ r := by
    intro eq
    have hp := pose.left (eq.symm ▸ slot : σ p = p)
    rw [← hp,old,card_singleton] at pc
    omega
  obtain ⟨ρ,fixed,route⟩ := act.route
  let j := ρ.symm p
  have jp : ρ j = p := ρ.apply_symm_apply p
  have take : B j = {z} := by rw [route,Function.comp_apply,jp,Function.update_of_ne pr,old]
  by_cases eq : j = p
  · exact eq ▸ take
  have jt : j ≠ t := fun e => (distinct paid).1 (jp.symm.trans ((congrArg ρ e).trans fixed.hole))
  have low := (quiet j eq).trans (pose.rise j)
  rcases act.better j with same|up
  · exact (eq (pose_unique paid pose parts jt (distinct paid).1
      (x := z) (by rw [← same,take]; simp) (by rw [old];simp))).elim
  rw [take] at up
  exact (not_lt_of_ge low (by simpa only [value,sum_singleton] using up)).elim

/-- Old floors are enough to certify the next start after a true
replacement, including a pair which overlaps the discharged earlier pair. -/
theorem PlainPair.block (d : PlainPair v C O p t m L P Q A σ)
    (nn : ∀ i z, 0 ≤ v i z) (stable : Preserved v C O p t m L)
    (po : Pose v O p t m D (O m) V τ) (pa : Parts C D N (O m))
    (dc : 2 ≤ D.card) (kept : L V) (rise : Rise v A V)
    (slot : τ r = p) (step : Slide v O t V W r K)
    (sub : K ⊆ N) (two : K.card = 2) : False := by
  obtain ⟨ρ,picked⟩ := po.shift_left slot step
  have seed : ∃ j, ¬ Home v O t j ∧ value v j (O j) ≤ value v j (D ∪ (N \ K)) := by
    refine ⟨r,step.source,(po.rise r).trans ?_⟩
    rw [po.left slot]
    exact mono_value nn r subset_union_left
  obtain ⟨j,strict⟩ := step.improved
  exact d.opt K _ W ρ picked (pa.discharge sub) two seed (stable po pa dc kept slot step)
    ⟨rise.trans step.better.rise,j,(rise j).trans_lt strict⟩

end EFXNPlusFive.CommonTopMenu
