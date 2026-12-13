import EFXNPlusFive.CommonPlainPad

/-! Reach the original mixed claimant and keep the real exterior ticket.
The two central slots may then be used in either order, with all
heads still paid even if the exterior ticket is a triple. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

structure PlainLedger (v : I → G → ℝ) (C P : Finset G) (p m : I)
    (h z f x : G) (V : I → Finset G) : Prop where
  stock : Ledger (insert z C) V
  atP : V p = {z,x}
  atM : V m = {h,f}
  regular : ∀ i, V i = P ∨ (V i ⊆ insert z C ∧ (V i).card = 2) ∨ ∃ y, V i = {y}
  paid : ∀ i, Other p m i → v i h ≤ value v i (V i) ∧
    v i z ≤ value v i (V i) ∧ Heads v i P (value v i (V i))

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_centre_board (hm : Home v O t m) (tk : Home v O t k)
    (cp : c ∈ O p) (bid : value v k (O k) < value v k {c,u})
    (pose : Pose v O p t m P (O m) A σ)
    (stock : Stock C P {c,u} {h,f} x) (bare : A p = {z}) (zc : z ∉ C)
    (quiet : ∀ j, j ≠ p → v j z ≤ value v j (O j)) (pay : Early.Guarded v A P)
    (low : ∀ j, Home v O t j → value v j P < v j h) :
    ∃ V, PlainLedger v C P p m h z f x V := by
  obtain ⟨pt,pm,tm⟩ := distinct s.paid
  let base := s.inside_setup hm
  let Z := board O p t m P {c,u} {h,f}
  have pout : ¬ Home v O t p := fun path => pt (s.psource.no_entry path).symm
  have oldL (i : I) (out : ¬ Home v O t i) : Z (σ i) = A i := by
    have nt : σ i ≠ t := fun e => pose.frozen.out out (e ▸ (.refl : Home v O t t))
    have nm : σ i ≠ m := fun e => pose.frozen.out out (e.symm ▸ hm)
    rw [pose.mounts,Function.comp_apply]
    simp [Z,board,nt,nm]
  have original : Z (σ p) = {z} := (oldL p pout).trans bare
  have notM := (s.mixed_buyer cp bid).2.1
  obtain ⟨τ,rt⟩ := route s.trial.clear tk
  have off (i : I) (out : ¬ Home v O t i) : τ i = i :=
    by_contra fun ne => out (rt.along i ne).1
  have stay : τ m = m := by_contra fun ne => notM (rt.along m ne).2
  let ρ := τ.trans σ
  let F := Function.update Z (σ p) ({z,x} : Finset G) ∘ ρ
  have fp : F p = {z,x} := by simp [F,ρ,off p pout]
  have rest (i : I) (ip : i ≠ p) : F i = Z (σ (τ i)) := by
    have ne : σ (τ i) ≠ σ p := fun eq => ip (τ.injective ((σ.injective eq).trans (off p pout).symm))
    exact Function.update_of_ne ne _ _
  have fm : F m = {h,f} := by
    rw [rest m pm.symm,stay,pose.frozen m hm]
    simp [Z,board,pm.symm,tm.symm]
  have ledger : Ledger (insert z C) F := (plain_ledger s.paid stock zc original).permute ρ
  refine ⟨F,ledger,fp,fm,?_,?_⟩
  · intro i
    by_cases ip : i = p
    · subst i
      rw [fp]
      have zx : z ≠ x := fun e => zc (e.symm ▸ stock.xc)
      exact .inr (.inl ⟨by simp [insert_subset,stock.xc],card_pair zx⟩)
    rw [rest i ip]
    by_cases op : σ (τ i) = p
    · left; simp [Z,board,op]
    by_cases ot : σ (τ i) = t
    · right; left
      have cu : c ≠ u := fun e => pm (s.paid.unique _ _ c cp (by rw [s.topPair,e];simp))
      simpa [Z,board,ot,pt.symm] using
        (show ({c,u} : Finset G) ⊆ insert z C ∧ ({c,u} : Finset G).card = 2 from
          ⟨stock.patch.middle.2.trans (subset_insert ..),card_pair cu⟩)
    by_cases om : σ (τ i) = m
    · right; left
      simpa [Z,board,om,pm.symm,tm.symm] using
        (show ({h,f} : Finset G) ⊆ insert z C ∧ ({h,f} : Finset G).card = 2 from
          ⟨stock.patch.right.2.trans (subset_insert ..),le_antisymm
            (by simpa using (card_insert_le h ({f} : Finset G))) stock.patch.right.1⟩)
    obtain ⟨y,_,oy⟩ := s.paid.bare (σ (τ i)) (by simp [op,ot,om])
    exact Or.inr (Or.inr ⟨y,by simp [Z,board,op,ot,om,oy]⟩)
  intro i other
  by_cases home : Home v O t i
  · have gain : value v i (O i) ≤ value v i (F i) := by
      rw [rest i other.1]
      by_cases ik : i = k
      · subst i
        rw [rt.endslot,pose.frozen.hole]
        simpa [Z,board,pt.symm] using bid.le
      have live : Home v O t (τ i) ∧ value v i (O i) ≤ value v i (O (τ i)) := by
        rcases rt.loose i ik with eq|edge
        · rw [eq];exact ⟨home,le_rfl⟩
        exact ⟨home.tail edge,le_of_lt edge⟩
      have np : τ i ≠ p := fun e => pout (e ▸ live.1)
      have nt : τ i ≠ t := fun e => ik (τ.injective (e.trans rt.endslot.symm))
      have nm : τ i ≠ m := fun e => other.2 (τ.injective (e.trans stay.symm))
      rw [pose.frozen _ live.1]
      simpa [Z,board,np,nt,nm] using live.2
    have high := (base.cap i).trans gain
    exact ⟨high,(quiet _ other.1).trans gain,heads_of_ge s.trial.nn ((low i home).le.trans high)⟩
  rw [rest i other.1,off i home,oldL i home]
  exact ⟨(base.cap i).trans (pose.rise i),(quiet _ other.1).trans (pose.rise i),pay i⟩

end TwoLow
end EFXNPlusFive.CommonTopMenu
