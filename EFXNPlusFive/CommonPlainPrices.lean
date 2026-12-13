import EFXNPlusFive.CommonPlainLedger
import EFXNPlusFive.CommonPlainMeet

/-! Both centres must reject each covering offer h+f at their own
price for the same removed singleton. This is a direct alternative
between a literal completion and a paid three-plus-one pair deck. -/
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

theorem plain_pay_test (L : PlainLedger v C P p m h z f x V)
    (π : Equiv.Perm I) (outside : ∀ i, Other p m i → π i = i)
    (centres : ∀ i, i = p ∨ i = m →
      v i h ≤ value v i (V (π i)) ∧ v i z ≤ value v i (V (π i)) ∧
        Heads v i P (value v i (V (π i)))) : False := by
  have safe (i : I) : v i h ≤ value v i (V (π i)) ∧ v i z ≤ value v i (V (π i)) ∧
      Heads v i P (value v i (V (π i))) := by
    by_cases either : i = p ∨ i = m
    · exact centres i either
    have off : Other p m i := not_or.mp either
    rw [outside _ off]
    exact L.paid i off
  have bank : Bank v (insert z C) (V ∘ π) := by
    intro i y hy
    rcases mem_insert.mp hy with rfl|yc
    · exact (safe i).2.1
    exact (s.highest.best i y yc).trans (safe i).1
  apply (L.stock.permute π).finish s.trial.no s.trial.no4 _ bank
  intro i j
  change Heads v i (V (π j)) (value v i (V (π i)))
  rcases L.regular (π j) with eq|⟨sub,two⟩|⟨y,eq⟩
  · rw [eq];exact (safe i).2.2
  · exact pair_guard sub two bank i
  rw [eq];exact bare_heads ((s.trial.nn i h).trans (safe i).1)

theorem plain_centres (hm : Home v O t m) (tk : Home v O t k)
    (cp : c ∈ O p) (bid : value v k (O k) < value v k {c,u})
    (pose : Pose v O p t m P (O m) A σ) (parts : Parts C P Q (O m))
    (small : 2 ≤ P.card) (large : P.card ≤ 3) (cq : c ∈ Q)
    (bare : A p = {z}) (zc : z ∉ C) (quiet : ∀ j, j ≠ p → v j z ≤ value v j (O j))
    (big : v m h ≤ v m z) (pay : Early.Guarded v A P)
    (low : ∀ j, j = p ∨ Home v O t j → value v j P < v j h)
    (fq : f ∈ Q) (fc : f ≠ c) :
    value v p {h,f} < v p z ∧ value v m {h,f} < v m z := by
  obtain ⟨x,stock⟩ := s.plain_pad hm parts small large cq fq fc
  obtain ⟨V,board⟩ := s.plain_centre_board hm tk cp bid pose stock bare zc quiet pay
    (fun i hi => low i (.inr hi))
  have zp : v p h ≤ v p z := by
    simpa only [bare,value,sum_singleton] using (s.paid.paid p h s.highest.label).trans (pose.rise p)
  have lP := low p (Or.inl rfl)
  have lM := low m (Or.inr hm)
  have hp (i : I) : v i h ≤ value v i {h,f} := CommonTopRepair.atom_le s.trial.nn i (by simp)
  have vp (i : I) : v i z ≤ value v i {z,x} := CommonTopRepair.atom_le s.trial.nn i (by simp)
  constructor
  · apply lt_of_not_ge
    intro high
    apply s.plain_pay_test board (Equiv.swap p m)
      (fun _ hi => Equiv.swap_apply_of_ne_of_ne hi.1 hi.2)
    rintro i (rfl|rfl)
    · rw [Equiv.swap_apply_left,board.atM]
      exact ⟨hp _,high,heads_of_ge s.trial.nn (lP.le.trans (hp _))⟩
    rw [Equiv.swap_apply_right,board.atP]
    exact ⟨big.trans (vp _),vp _,heads_of_ge s.trial.nn (lM.le.trans (big.trans (vp _)))⟩
  apply lt_of_not_ge
  intro high
  apply s.plain_pay_test board (Equiv.refl I) (fun _ _ => rfl)
  rintro i (rfl|rfl)
  · rw [Equiv.refl_apply,board.atP]
    exact ⟨zp.trans (vp _),vp _,heads_of_ge s.trial.nn (lP.le.trans (zp.trans (vp _)))⟩
  rw [Equiv.refl_apply,board.atM]
  exact ⟨hp _,high,heads_of_ge s.trial.nn (lM.le.trans (hp _))⟩

/-- Every two goods on the T+g shelf are covered at the same private
sponsor price. Either both lie in the physically mounted low ticket or
one is a genuine free label for the preceding two-centre comparison. -/
theorem plain_pay_pairs (hm : Home v O t m) (tk : Home v O t k)
    (cp : c ∈ O p) (bid : value v k (O k) < value v k {c,u})
    (pose : Pose v O p t m P (O m) A σ) (parts : Parts C P Q (O m))
    (small : 2 ≤ P.card) (large : P.card ≤ 3) (cq : c ∈ Q)
    (bare : A p = {z}) (zc : z ∉ C) (quiet : ∀ j, j ≠ p → v j z ≤ value v j (O j))
    (big : v m h ≤ v m z) (pay : Early.Guarded v A P)
    (low : ∀ j, j = p ∨ Home v O t j → value v j P < v j h)
    (K : Finset G) (sub : K ⊆ insert g (O t)) (two : K.card = 2) :
    value v m K ≤ v m z := by
  by_cases within : K ⊆ P
  · exact (mono_value s.trial.nn m within).trans ((low m (.inr hm)).le.trans big)
  obtain ⟨f,fk,fp⟩ := not_subset.mp within
  have fq : f ∈ Q := by
    have both : f ∈ P ∪ Q := by
      rw [parts.same_left s.plain_base]
      exact mem_union_right _ (sub fk)
    exact (mem_union.mp both).resolve_left fp
  have fc : f ≠ c := fun eq => s.plain_base.pt c cp (eq ▸ sub fk)
  have cost := (s.plain_centres hm tk cp bid pose parts small large cq bare zc quiet big pay low fq fc).2
  have hf : h ≠ f := fun eq => parts.th f fq (eq ▸ s.at_m)
  obtain ⟨y,_,eq⟩ := split_pair two fk
  have yc := s.plain_base.core_middle (sub (by rw [eq];simp : y ∈ K))
  rw [eq,pair_comm f y]
  exact (major_pair s.trial.nn hf (s.highest.best m y yc)).trans cost.le

end TwoLow
end EFXNPlusFive.CommonTopMenu
