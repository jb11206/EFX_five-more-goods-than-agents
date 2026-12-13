import EFXNPlusFive.CommonSwapPrior

/-!
# Guarding the actual pair and swapped-triple maxima

The genuine disjoint earlier pair excludes a bare origin for the
complement of a b+g+x winner. For an objection to an alternate triple,
install that triple first and invoke the overlap-free [1844] exit. No
earlier overlapping ticket is treated as physically available.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

namespace TwoLow
variable (d : TwoLow v C rank O p t m h u g)
include d

theorem swap_guard (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (quiet : ∀ i, i ≠ p → v i z ≤ value v i (O i))
    (chosen : PlainPair v C O p t m (fun A => A p = {z}) P Q A σ)
    (cur : Pose v O p t m D (O m) B τ) (parts : Parts C D N (O m))
    (dc : D.card = 3) (nc : N.card = 3) (held : B p = {z}) (rise : Rise v A B)
    (pay : Early.Guarded v B D) (hist : SwapPrior v C D N h O t V) :
    Early.Guarded v B N := by
  have sz : 2 ≤ D.card := by rw [dc]; decide
  rcases d.active_only hm bad cur parts sz pay (.inr ⟨V,hist.earlier⟩) with guard|moved
  · exact guard
  obtain ⟨J,_,r,W,sub,js,_,_,_,_,step,slot⟩ := moved
  have small := card_lt_card sub
  exact (chosen.block d.trial.nn (hold_private d.paid quiet) cur parts sz held rise
    slot step sub.le (by omega)).elim

theorem all_alt_heads (rise : Rise v O B) (bank : ∀ x ∈ O t, Whole v B {x,g})
    (yt : y ∈ O t) : Early.Guarded v B (insert g ((O t).erase y)) := by
  intro i
  have count : ((O t).erase y).card = 2 := by rw [card_erase_of_mem yt,d.triple]
  exact pad_heads d.trial.nn count ((d.paid.efx i t y yt).trans (rise i))
    (fun f hf => bank _ (mem_of_mem_erase hf) i)

theorem alt_forbidden (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (ab : O p = {a,b}) (zc : z ∉ C) (quiet : ∀ i, i ≠ p → v i z ≤ value v i (O i))
    (cap : v m h ≤ v m z)
    (chosen : PlainPair v C O p t m (fun A => A p = {z}) P Q A σ)
    (cur : Pose v O p t m D (O m) B τ) (parts : Parts C D N (O m))
    (dc : 2 ≤ D.card) (held : B p = {z}) (rise : Rise v A B)
    (bank : ∀ x ∈ O t, Whole v B {x,g})
    (path : Walk (Away v O t B) (τ.symm p) i)
    (yt : y ∈ O t) (oldb : Whole v O {b,y})
    (paid : Heads v m (insert g ((O t).erase y)) (v m z)) :
    value v i (insert g ((O t).erase y)) ≤ value v i (B i) := by
  apply le_of_not_gt
  intro high
  have out : ¬ Home v O t (τ.symm p) := by
    intro he
    have e' := (τ.apply_symm_apply p).symm.trans (cur.frozen _ he)
    exact (distinct d.paid).1 (d.psource.no_entry (e'.symm ▸ he)).symm
  have off := away_forward out path
  obtain ⟨W,act⟩ := give cur.clear path off high
  obtain ⟨ρ,fresh⟩ := cur.shift_left (τ.apply_symm_apply p) act
  have pin := hold_private d.paid quiet cur parts dc held (τ.apply_symm_apply p) act
  have before := d.all_alt_heads cur.rise bank yt
  have guard : Early.Guarded v W (insert g ((O t).erase y)) :=
    fun j => Heads.raise (before j) (act.better.rise j)
  have cheap : Heads v p (insert g ((O t).erase y)) (v p h) := heads_of_ge d.trial.nn
    ((mono_value d.trial.nn _ (insert_subset_insert g (erase_subset _ _))).trans
      (d.plain_pg_low hm bad chosen quiet cap).le)
  obtain ⟨U,δ,post,up,more,k,inc⟩ :=
    d.alt_exit hm bad ab yt fresh pin zc quiet guard oldb cheap cap paid
  have gy : a ≠ y := fun e' => (distinct d.paid).1
    (d.paid.unique p t _ (show a ∈ O p by rw [ab];simp) (e'.symm ▸ yt))
  have sub : ({a,y} : Finset G) ⊆ insert y (O p) := by rw [ab]; simp [insert_subset]
  have seed := (cur.rise i).trans high.le
  have better := rise.trans act.better.rise
  exact chosen.opt _ _ U δ post ((d.alt_parts yt).discharge sub) (card_pair gy)
    ⟨i,off,seed.trans (mono_value d.trial.nn _ subset_union_left)⟩ up
    ⟨better.trans more,k,(better k).trans_lt inc⟩

end TwoLow
#print axioms TwoLow.swap_guard
#print axioms TwoLow.alt_forbidden
end EFXNPlusFive.CommonTopMenu
