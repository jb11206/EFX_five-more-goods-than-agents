import EFXNPlusFive.CommonTOnlyFirstBill
import EFXNPlusFive.CommonStock

/-! The same two frozen paths also forbid four paid physical pairs,
with one label from C genuinely unused. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C K T M : Finset G}
  {p t m i j r : I} {rank : I → ℕ} {h u g z f : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem exterior_private_four (hm : Home v O t m) (off : ¬ Home v O t i)
    (rr : r ∉ ({p,t,m} : Finset I)) (zc : z ∉ C) (zr : O r = {z}) (ri : Home v O r i)
    (jz : TOnly v O p t m j)
    (iBid : value v i (O i) ≤ value v i K) (jBid : value v j (O j) ≤ value v j T)
    (patch : Patch C K T M) (sizes : K.card = 2 ∧ T.card = 2 ∧ M.card = 2)
    (fc : f ∈ C) (fk : f ∉ K) (ft : f ∉ T) (fm : f ∉ M)
    (paysP : ∀ x ∈ insert z C, v p x ≤ value v p {z,f})
    (paysM : ∀ x ∈ insert z C, v m x ≤ value v m M)
    (bank : ∀ l, l ≠ p → l ≠ m → ∀ x ∈ insert z C, v l x ≤ value v l (O l)) :
    False := by
  classical
  let B := board O p t m K T M
  let A := Function.update B r ({z,f} : Finset G)
  let V := board (swapIn O r K) p t m {z,f} T M
  obtain ⟨pt,pm,tm⟩ := distinct s.paid
  have rr' : r ≠ p ∧ r ≠ t ∧ r ≠ m := by simpa using rr
  have deck := patch.deck_new s.paid
  have old : B r = {z} := by simpa [B,board,rr'.1,rr'.2.1,rr'.2.2] using zr
  have atP : B p = K := by simp [B,board]
  have atT : B t = T := by simp [B,board,pt.symm]
  have atM : B m = M := by simp [B,board,pm.symm,tm.symm]
  have fresh (l : I) : f ∉ B l := by
    by_cases lp : l = p
    · rwa [lp,atP]
    by_cases lt' : l = t
    · rwa [lt',atT]
    by_cases lm : l = m
    · rwa [lm,atM]
    exact fun hx => (show l ∉ ({p,t,m} : Finset I) by simp [lp,lt',lm]) ((deck.where_active l hx).mp fc)
  have two (l : I) (active : l ∈ ({p,t,m} : Finset I)) : (B l).card = 2 := by
    simp only [mem_insert,mem_singleton] at active
    rcases active with rfl|rfl|rfl
    · rw [atP,sizes.1]
    · rw [atT,sizes.2.1]
    rw [atM,sizes.2.2]
  have ledger := ledger_of_pad deck fresh fc zc old (.inl two)
  have swap_eq (l : I) : A (Equiv.swap p r l) = V l := by
    by_cases lp : l = p
    · simp [lp,A,V,board]
    by_cases lr : l = r
    · simp [lr,A,V,atP,board,swapIn,rr'.1,rr'.2.1,rr'.2.2,rr'.1.symm]
    rw [Equiv.swap_apply_of_ne_of_ne lp lr]
    simp [A,V,B,board,swapIn,lp,lr]
  obtain ⟨σ,sp,sm,_,_,gain⟩ :=
    s.exterior_private_routes (P:={z,f}) (M:=M) hm off rr ri jz iBid jBid
  let τ := σ.trans (Equiv.swap p r)
  have price : Bank v (insert z C) (A ∘ τ) := by
    intro l x hx
    change v l x ≤ value v l (A (Equiv.swap p r (σ l)))
    rw [swap_eq]
    by_cases lp : l = p
    · subst l
      simpa [V,sp,board] using paysP x hx
    by_cases lm : l = m
    · subst l
      simpa [V,sm,board,pm.symm,tm.symm] using paysM x hx
    exact (bank l lp lm x hx).trans (gain l lp lm)
  have efx : LiteralEFX v (A ∘ τ) := by
    intro l k
    let L := σ k
    have eq : A (τ k) = V L := swap_eq L
    change Heads v l (A (τ k)) (value v l (A (τ l)))
    rw [eq]
    have fund {w : G} (hw : w ∈ insert z C) : v l w ≤ value v l (A (τ l)) :=
      price l w hw
    have forPair (X : Finset G) (n : X.card = 2) (sub : X ⊆ insert z C) :
        Heads v l X (value v l (A (τ l))) := by
      obtain ⟨x,y,_,state⟩ := card_eq_two.mp n
      rw [state]
      exact pair_heads s.trial.nn (fund (sub (by simp [state]))) (fund (sub (by simp [state])))
    by_cases lp : L = p
    · rw [show V L = {z,f} by simp [V,lp,board]]
      exact pair_heads s.trial.nn (fund (mem_insert_self ..)) (fund (mem_insert_of_mem fc))
    by_cases lt' : L = t
    · rw [show V L = T by simp [V,lt',board,pt.symm]]
      exact forPair T sizes.2.1 (patch.middle.2.trans (subset_insert ..))
    by_cases lm : L = m
    · rw [show V L = M by simp [V,lm,board,pm.symm,tm.symm]]
      exact forPair M sizes.2.2 (patch.right.2.trans (subset_insert ..))
    by_cases lr : L = r
    · rw [show V L = K by simp [V,board,lr,rr'.1,rr'.2.1,rr'.2.2,swapIn]]
      exact forPair K sizes.1 (patch.left.2.trans (subset_insert ..))
    obtain ⟨q,_,oq⟩ := s.paid.bare L (by simp [lp,lt',lm])
    rw [show V L = {q} by simpa [V,board,swapIn,lp,lt',lm,lr] using oq]
    exact bare_heads (sum_nonneg fun x _ => s.trial.nn l x)
  exact (ledger.permute τ).finish s.trial.no s.trial.no4 efx price
end TwoLow
#print axioms TwoLow.exterior_private_four
end EFXNPlusFive.CommonTopMenu
