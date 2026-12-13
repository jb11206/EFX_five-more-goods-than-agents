import EFXNPlusFive.CommonSwapGuard

/-!
# The actual swapped winner and both of its controlled families [1544]

The installed index x is chosen afresh, not identified with the earlier
index y. The charged cone and all prices refer to the actual selected
permutation, including the all-G guard inherited from the start.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

structure SwapWinner (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (h a b g z x : G) (B : I → Finset G) (ρ : Equiv.Perm I) : Prop where
  label : x ∈ O t
  pose : Pose v O p t m {b,g,x} (O m) B ρ
  held : B p = {z}
  parts : Parts C {b,g,x} (insert a ((O t).erase x)) (O m)
  charged : Early.Guarded v B {b,g,x}
  other : Early.Guarded v B (insert a ((O t).erase x))
  low : ∀ i, Home v O t i ∨ i = p →
    value v i {b,g,x} < v i h ∧ value v i (insert a ((O t).erase x)) < v i h
  allG : ∀ f ∈ O t, Whole v B {f,g}
  coneB : ∀ i, Walk (Away v O t B) (ρ.symm p) i → ∀ f ∈ O t, value v i {b,g,f} ≤ value v i (B i)
  coneJ : ∀ i, Walk (Away v O t B) (ρ.symm p) i → ∀ f ∈ O t,
    value v i (insert g ((O t).erase f)) ≤ value v i (B i)

namespace TwoLow

theorem swapped_winner (d : TwoLow v C rank O p t m h u g)
    (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u) (ab : O p = {a,b})
    (zc : z ∉ C) (quiet : ∀ i, i ≠ p → v i z ≤ value v i (O i))
    (cap : v m h ≤ v m z) (bg : Whole v O {b,g})
    (bank : ∀ x ∈ O t, Whole v O {b,x})
    (chosen : PlainPair v C O p t m (fun A => A p = {z}) P Q A σ)
    (yt : y ∈ O t) (initial : Pose v O p t m {b,g,y} (O m) V τ)
    (start : Rise v A V) (held : V p = {z}) (allG : ∀ x ∈ O t, Whole v V {x,g})
    (early : ∀ x ∈ O t, ∃ f ∈ (O t).erase x, ∃ W ρ,
      Pose v O p t m {a,f} (O m) W ρ ∧ W p = {z} ∧ Whole v W {x,g})
    (cheap : ∀ x ∈ O t, Heads v m (insert g ((O t).erase x)) (v m z)) :
    ∃ x B ρ, SwapWinner v C O p t m h a b g z x B ρ := by
  obtain ⟨x,B,ρ,s⟩ := swapped_choice yt initial held
  have xt := s.label
  have ap : a ∈ O p := by rw [ab];simp
  have bp : b ∈ O p := by rw [ab];simp
  have parts := d.swapped_parts ab xt
  have bc := d.swapped_size bp xt
  have dc := d.swapped_other_size ap xt
  have gbank := fun f (h' : f ∈ O t) => (allG f h').up s.retain
  have pay := d.swapped_head xt s.pose.rise bg (bank _ xt) (gbank x xt)
  obtain ⟨f,hf,W,δ,pre,_,prepay⟩ := early x xt
  have af : a ≠ f := fun he => (distinct d.paid).1 (d.paid.unique _ _ _ ap (he.symm ▸ mem_of_mem_erase hf))
  have sub : ({a,f} : Finset G) ⊆ insert a ((O t).erase x) :=
      insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hf))
  have guard := d.swapped_head xt pre.rise bg (bank _ xt) prepay
  have pri := d.swap_prior hm parts bc dc pre (card_pair af) sub guard
  have rise := start.trans s.retain
  have other := d.swap_guard hm bad quiet chosen s.pose parts bc dc s.held rise pay pri
  have low := d.swap_low hm bad s.pose parts bc s.held cap pay other pri
  exact ⟨x,B,ρ,xt,s.pose,s.held,parts,pay,other,low,gbank,
    fun _ path _ ft => d.swapped_cone ab quiet s path ft,
    fun _ path _ ft => d.alt_forbidden hm bad ab zc quiet cap chosen s.pose parts
      (by rw [bc];decide) s.held rise gbank path ft (bank _ ft) (cheap _ ft)⟩

end TwoLow
#print axioms TwoLow.swapped_winner
end EFXNPlusFive.CommonTopMenu
