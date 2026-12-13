import EFXNPlusFive.CommonPlainPair

/-! The old cone of the discharged ticket contains every row genuinely
changed by a slide, even with subsequent cycle clearing. This gives all
heads of the new complementary triple at the *pre*-shift prices. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

/-- Trace a changed seat backwards through the final permutation. If
a nonempty changed component missed the source cone, every one of its
old occupied seats would have a strict predecessor in that component. -/
theorem Slide.changed (step : Slide v O t A B r K) (clear : Settled v O t A)
    (inj : ∀ i j, ¬ Home v O t i → ¬ Home v O t j → A i = A j → i = j)
    (gain : value v k (A k) < value v k (B k)) :
    Walk (Away v O t A) r k := by
  classical
  obtain ⟨ρ,pin,rule⟩ := step.route
  by_contra missed
  let S := univ.filter (fun i => value v i (A i) < value v i (B i) ∧ ¬ Walk (Away v O t A) r i)
  obtain ⟨i,hi,src⟩ := clear S ⟨k,mem_filter.mpr ⟨mem_univ _,gain,missed⟩⟩
  obtain ⟨strict,skip⟩ := (mem_filter.mp hi).2
  have ir : i ≠ r := fun e => skip (e ▸ (.refl : Walk (Away v O t A) r r))
  have move : ρ i ≠ i := by
    intro fixed
    rw [rule,Function.comp_apply,fixed,Function.update_of_ne ir] at strict
    exact lt_irrefl _ strict
  have out : ¬ Home v O t i := fun home => move (pin i home)
  let j := ρ.symm i
  have ji : ρ j = i := ρ.apply_symm_apply i
  have jout : ¬ Home v O t j := fun home => out ((pin j home).symm.trans ji ▸ home)
  have take : B j = A i := by rw [rule,Function.comp_apply,ji,Function.update_of_ne ir]
  have jgain := (step.better j).resolve_left (fun same =>
    move ((congrArg ρ (inj i j out jout (take.symm.trans same))).trans ji))
  have edge : Away v O t A j i := ⟨jout,out,by rw [take] at jgain;exact jgain⟩
  exact src j (mem_filter.mpr ⟨mem_univ _,jgain,fun path => skip (path.tail edge)⟩) edge

theorem PlainPair.injective (d : PlainPair v C O p t m L P Q A σ)
    (paid : PaidThree v C {p,t,m} O) (hm : Home v O t m) :
    ∀ i j, ¬ Home v O t i → ¬ Home v O t j → A i = A j → i = j := by
  intro i j io jo eq
  have it : i ≠ t := fun e => io (e ▸ (.refl : Home v O t t))
  have jt : j ≠ t := fun e => jo (e ▸ (.refl : Home v O t t))
  have has : (A i).Nonempty := by
    by_cases ip : σ i = p
    · rw [d.pose.left ip]
      exact card_pos.mp (by rw [d.pair];decide)
    have im : σ i ≠ m := fun e => d.pose.frozen.out io (e.symm ▸ hm)
    rw [d.pose.aside ip im]
    exact (deck paid).assigned _
  obtain ⟨y,yi⟩ := has
  exact pose_unique paid d.pose d.parts it jt yi (eq ▸ yi)

theorem PlainShift.prepaid (sh : PlainShift v C O p t m h L P Q A σ K x B τ)
    (base : Setup v C rank O p t m h) (stable : Preserved v C O p t m L) :
    Early.Guarded v A (insert x P) := by
  have d := sh.chosen
  have final := d.parts.complement sh.remain sh.xk
  intro j y yN
  let J := (insert x P).erase y
  have sub : J ⊆ insert x P := erase_subset _ _
  have two : J.card = 2 := by
    change ((insert x P).erase y).card = 2
    rw [card_erase_of_mem yN,card_insert_of_notMem sh.xp,d.pair]
  apply le_of_not_gt
  intro want
  have gain := want.trans_le (sh.after j y yN)
  have path := sh.step.changed d.pose.clear (d.injective base.state.paid base.inside) gain
  have jout := away_forward sh.src.1 path
  obtain ⟨W,act⟩ := give d.pose.clear path jout want
  obtain ⟨ρ,pose⟩ := d.pose.shift_left (σ.apply_symm_apply p) act
  obtain ⟨k,out,bid⟩ := sh.claim
  have seed : ∃ j, ¬ Home v O t j ∧ value v j (O j) ≤ value v j (K ∪ (insert x P \ J)) :=
    ⟨k,out,((d.pose.rise k).trans bid.le).trans (mono_value base.state.nn k subset_union_left)⟩
  exact d.opt J _ W ρ pose (final.discharge sub) two seed
    (stable d.pose d.parts d.pair.ge d.keep (σ.apply_symm_apply p) act)
    ⟨act.better.rise,act.improved⟩

end EFXNPlusFive.CommonTopMenu
