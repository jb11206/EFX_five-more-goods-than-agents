import EFXNPlusFive.CommonTOnlyPaths

/-! Literal completion tests using the two private routes. Only the two
central prices need to be checked afresh; the noncentral budgets inherit
the original guarded heads. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C K P T M : Finset G}
  {p t m i j r : I} {rank : I → ℕ} {h u g z : G}

def FourHeads (v : I → G → ℝ) (K P T M : Finset G) (i : I) (w : ℝ) : Prop :=
  Heads v i P w ∧ Heads v i T w ∧ Heads v i M w ∧ Heads v i K w

theorem FourHeads.raise {i : I} {w a : ℝ} (price : FourHeads v K P T M i w)
    (le : w ≤ a) : FourHeads v K P T M i a :=
  ⟨Heads.raise price.1 le, Heads.raise price.2.1 le,
    Heads.raise price.2.2.1 le, Heads.raise price.2.2.2 le⟩

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem exterior_private_trial (hm : Home v O t m) (off : ¬ Home v O t i)
    (rr : r ∉ ({p,t,m} : Finset I)) (zr : O r = {z}) (ri : Home v O r i)
    (jz : TOnly v O p t m j)
    (iBid : value v i (O i) ≤ value v i K) (jBid : value v j (O j) ≤ value v j T)
    (cover : ∀ x ∈ insert z C, x ∈ P ∨ x ∈ T ∨ x ∈ M ∨ x ∈ K)
    (mass : P.card + T.card + M.card + K.card ≤ 9)
    (paysP : FourHeads v K P T M p (value v p P))
    (paysM : FourHeads v K P T M m (value v m M))
    (bank : ∀ l, l ≠ p → l ≠ m → FourHeads v K P T M l (value v l (O l))) :
    False := by
  obtain ⟨σ,sp,sm,_,_,gain⟩ :=
    s.exterior_private_routes (P:=P) (M:=M) hm off rr ri jz iBid jBid
  apply Swing.close4 s.trial rr zr cover mass σ
  intro l
  change FourHeads v K P T M l (value v l (board (swapIn O r K) p t m P T M (σ l)))
  obtain ⟨_,pm,tm⟩ := distinct s.paid
  by_cases lp : l = p
  · subst l
    simpa [sp,board] using paysP
  by_cases lm : l = m
  · subst l
    simpa [sm,board,pm.symm,tm.symm] using paysM
  exact (bank l lp lm).raise (gain l lp lm)

end TwoLow
#print axioms TwoLow.exterior_private_trial
end EFXNPlusFive.CommonTopMenu
