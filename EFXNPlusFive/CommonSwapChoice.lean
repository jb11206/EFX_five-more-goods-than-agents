import EFXNPlusFive.CommonPlainInlet
import EFXNPlusFive.CommonAltExit

/-!
# Swap the real exterior triple, with coordinatewise lower bounds [1544]

A winner may use a different atom x from the starting triple. Each
candidate retains *all* starting prices, not merely the original weak
floor or the total utility. Its current active cone cannot supply any
other ticket of this same family.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

structure Swapped (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (b g z x : G) (V A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  label : x ∈ O t
  pose : Pose v O p t m {b,g,x} (O m) A σ
  held : A p = {z}
  retain : Rise v V A
  opt : ∀ y ∈ O t, ∀ B τ, Pose v O p t m {b,g,y} (O m) B τ → B p = {z} →
    ¬(Rise v A B ∧ ∃ i, value v i (A i) < value v i (B i))

theorem swapped_choice (yt : y ∈ O t)
    (pose : Pose v O p t m {b,g,y} (O m) V τ) (held : V p = {z}) :
    ∃ x A σ, Swapped v O p t m b g z x V A σ := by
  let legal (D : Finset G) (B : I → Finset G) :=
    (∃ x ∈ O t, D = {b,g,x}) ∧ B p = {z} ∧ Rise v V B
  obtain ⟨D,A,σ,mounted,⟨⟨x,hx,rfl⟩,kept,rise⟩,best⟩ :=
    choose_inner legal ⟨_,_,_,pose,⟨y,yt,rfl⟩,held,fun _ => le_rfl⟩
  refine ⟨x,A,σ,hx,mounted,kept,rise,?_⟩
  intro f hf B ρ fresh pin improve
  exact best _ _ _ fresh ⟨⟨f,hf,rfl⟩,pin,rise.trans improve.1⟩ improve

namespace TwoLow
variable (d : TwoLow v C rank O p t m h u g)
include d

theorem swapped_parts (ab : O p = {a,b}) (xt : x ∈ O t) :
    Parts C {b,g,x} (insert a ((O t).erase x)) (O m) := by
  have pp := d.plain_base
  rw [ab] at pp
  have ne : a ≠ b := by
    intro he
    have card := d.pair
    rw [ab,he,insert_eq_of_mem (mem_singleton_self _),card_singleton] at card
    contradiction
  have ga : g ≠ a := fun e => pp.pt a (by simp) (by simp [e])
  have xa : x ≠ a := fun e => pp.pt a (by simp) (mem_insert_of_mem (e ▸ xt))
  have bt : b ∉ O t := fun e => pp.pt b (by simp) (mem_insert_of_mem e)
  have sq : ({b,g,x} : Finset G) ∪ insert a ((O t).erase x) =
      ({a,b} : Finset G) ∪ insert g (O t) := by
    ext r
    have h' : r = x → r ∈ O t := fun e => e.symm ▸ xt
    simp only [mem_insert,mem_union,mem_singleton,mem_erase]
    tauto
  have out (r : G) (hr : r ∈ ({b,g,x} : Finset G) ∪ insert a ((O t).erase x)) :
      r ∉ O m := by
    rw [sq,mem_union] at hr
    exact hr.elim (pp.ph r) (pp.th r)
  refine ⟨?_,?_,fun _ he => out _ (mem_union_left _ he),
    fun _ he => out _ (mem_union_right _ he)⟩
  · intro r
    rw [pp.cover,← or_assoc,← mem_union,← sq,mem_union,or_assoc]
  intro r hr
  rw [mem_insert,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl <;> simp [ne.symm,ga,xa,bt,d.spare.free t]

theorem swapped_size (bp : b ∈ O p) (xt : x ∈ O t) :
    ({b,g,x} : Finset G).card = 3 := by
  have bg : b ≠ g := fun e => d.spare.free p (e ▸ bp)
  have gx : g ≠ x := fun e => d.spare.free t (e.symm ▸ xt)
  have bx : b ≠ x := fun e => (distinct d.paid).1 (d.paid.unique _ _ _ bp (e.symm ▸ xt))
  rw [card_insert_of_notMem (by simp [bg,bx]),card_pair gx]

theorem swapped_other_size (ap : a ∈ O p) (xt : x ∈ O t) :
    (insert a ((O t).erase x)).card = 3 := by
  have at' : a ∉ O t := fun h' => (distinct d.paid).1 (d.paid.unique _ _ _ ap h')
  rw [card_insert_of_notMem (by simp [at']),card_erase_of_mem xt,d.triple]

theorem swapped_head (xt : x ∈ O t) (rise : Rise v O A) (bg : Whole v O {b,g})
    (bank : Whole v O {b,x}) (gx : Whole v A {x,g}) : Early.Guarded v A {b,g,x} := by
  intro i
  have ne : g ≠ x := fun e => d.spare.free t (e.symm ▸ xt)
  refine pad_heads d.trial.nn (card_pair ne) (by rw [pair_comm]; exact gx i) ?_
  intro e he
  rw [mem_insert,mem_singleton] at he
  rw [pair_comm]
  rcases he with rfl | rfl
  · exact (bg i).trans (rise i)
  exact (bank i).trans (rise i)

theorem swapped_cone (ab : O p = {a,b}) (quiet : ∀ i, i ≠ p → v i z ≤ value v i (O i))
    (s' : Swapped v O p t m b g z x V A σ)
    (path : Walk (Away v O t A) (σ.symm p) i) (yt : y ∈ O t) :
    value v i {b,g,y} ≤ value v i (A i) := by
  apply le_of_not_gt
  intro high
  have out : ¬ Home v O t (σ.symm p) := by
    intro he
    have e' := (σ.apply_symm_apply p).symm.trans (s'.pose.frozen _ he)
    exact (distinct d.paid).1 (d.psource.no_entry (e'.symm ▸ he)).symm
  obtain ⟨B,act⟩ := give s'.pose.clear path (away_forward out path) high
  obtain ⟨ρ,fresh⟩ := s'.pose.shift_left (σ.apply_symm_apply p) act
  have three := d.swapped_size (b:=b) (by rw [ab];simp) s'.label
  have held := hold_private d.paid quiet s'.pose (d.swapped_parts ab s'.label)
    (by rw [three]; decide) s'.held (σ.apply_symm_apply p) act
  exact s'.opt y yt B ρ fresh held ⟨act.better.rise,act.improved⟩

end TwoLow
#print axioms swapped_choice
#print axioms TwoLow.swapped_cone
end EFXNPlusFive.CommonTopMenu
