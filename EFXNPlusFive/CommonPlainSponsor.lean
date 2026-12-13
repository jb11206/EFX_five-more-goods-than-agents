import EFXNPlusFive.CommonPlainPrices

/-! The same sponsor is used throughout. No transfer between private
starts, and no payment assumption imported from a later G sweep. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_max_pairs (hm : Home v O t m)
    (d : PlainPair v C O p t m (fun A => A p = {z}) P Q A σ)
    (zc : z ∉ C) (quiet : ∀ j, j ≠ p → v j z ≤ value v j (O j)) (big : v m h ≤ v m z)
    (tk : Home v O t k) (cp : c ∈ O p)
    (bid : value v k (O k) < value v k {c,u}) :
    ∀ K ⊆ insert g (O t), K.card = 2 → value v m K ≤ v m z := by
  have bad : ¬ HomeMixed v O p t u := fun all => not_lt_of_ge (all k tk c cp) bid
  have cap := (s.inside_setup hm).guard_pair d.parts.swap.core_middle d.pair d.pose.rise
  have off (miss : c ∉ P) : c ∈ Q := by
    have mem : c ∈ P ∪ Q := by
      rw [d.parts.same_left s.plain_base]
      exact mem_union_left _ cp
    exact (mem_union.mp mem).resolve_left miss
  rcases s.pair_plain_cases hm bad (hold_private s.paid quiet) d with ⟨guard,low⟩|⟨J,y,B,τ,sh⟩
  · have pLow := s.pair_centre_low hm bad d big guard low
    have miss := s.plain_handback hm tk cp bid d big guard low pLow.2
    apply s.plain_pay_pairs hm tk cp bid d.pose d.parts d.pair.ge (by rw [d.pair];decide)
      (off miss) d.keep zc quiet big cap
    rintro j (rfl|home)
    · exact pLow.1
    exact (low _ home).1
  have pLow := s.shift_centre_low hm bad sh quiet big
  have both (j : I) (side : j = p ∨ Home v O t j) :
      value v j J < v j h ∧ value v j (insert y P) < v j h := by
    rcases side with rfl|home
    · exact pLow
    exact sh.low _ home
  by_cases owns : c ∈ P
  · have pa := d.parts.complement sh.remain sh.xk
    have pay : Early.Guarded v B J := fun j => Heads.raise (sh.before j) (sh.step.better.rise j)
    exact s.plain_pay_pairs hm tk cp bid sh.pose pa (by rw [sh.triple];decide) sh.triple.le
      (mem_insert_of_mem owns) sh.keep zc quiet big pay (fun i side => (both i side).1)
  exact s.plain_pay_pairs hm tk cp bid d.pose d.parts d.pair.ge (by rw [d.pair];decide)
    (off owns) d.keep zc quiet big cap (fun i side =>
      (mono_value s.trial.nn i (subset_insert y P)).trans_lt (both i side).2)

theorem plain_sponsor_pairs (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g})
    (pose : Pose v O p t m {x,g} (O m) A σ) (bare : A p = {z})
    (zc : z ∉ C) (quiet : ∀ j, j ≠ p → v j z ≤ value v j (O j)) :
    ∀ K ⊆ insert g (O t), K.card = 2 → value v m K ≤ v m z := by
  have bad : ¬ HomeMixed v O p t u := s.inside_mixed_closed hm hx bid
  unfold HomeMixed at bad
  push Not at bad
  obtain ⟨k,hk,c,cp,offer⟩ := bad
  obtain ⟨e,ne,pe⟩ := split_pair s.pair cp
  have high := (s.g_sponsor_centres pose pe ne hx hm hk offer bare zc quiet e (mem_insert_self ..)).2
  have big := (CommonTopRepair.atom_le s.trial.nn m (by simp : h ∈ ({h,e} : Finset G))).trans high.le
  have pout : ¬ Home v O t p := fun path => (distinct s.paid).1 (s.psource.no_entry path).symm
  have xg : x ≠ g := fun eq => s.spare.free t (eq ▸ hx)
  obtain ⟨P,Q,B,τ,d⟩ := plain_choose (fun A => A p = {z}) pose (s.plain_g_parts hx)
    (card_pair xg) ⟨p,pout,mono_value s.trial.nn p subset_union_left⟩ bare
  exact s.plain_max_pairs hm d zc quiet big hk cp offer

theorem plain_sponsor_pays (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g})
    (pose : Pose v O p t m {x,g} (O m) A σ) (bare : A p = {z})
    (zc : z ∉ C) (quiet : ∀ j, j ≠ p → v j z ≤ value v j (O j)) :
    ∀ y ∈ O t, value v m {y,g} ≤ v m z := by
  intro y yt
  exact s.plain_sponsor_pairs hm hx bid pose bare zc quiet {y,g} (by simp [insert_subset,yt])
    (card_pair (fun eq => s.spare.free t (eq ▸ yt)))

theorem plain_sponsor_heads (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g})
    (pose : Pose v O p t m {x,g} (O m) A σ) (bare : A p = {z})
    (zc : z ∉ C) (quiet : ∀ j, j ≠ p → v j z ≤ value v j (O j)) :
    ∀ y ∈ O t, Heads v m (insert g ((O t).erase y)) (v m z) := by
  intro y yt f hy
  apply s.plain_sponsor_pairs hm hx bid pose bare zc quiet
  · exact (erase_subset ..).trans (insert_subset_insert g (erase_subset ..))
  rw [card_erase_of_mem hy,card_insert_of_notMem (fun yes => s.spare.free t (mem_of_mem_erase yes)),
    card_erase_of_mem yt,s.triple]

end TwoLow
end EFXNPlusFive.CommonTopMenu
