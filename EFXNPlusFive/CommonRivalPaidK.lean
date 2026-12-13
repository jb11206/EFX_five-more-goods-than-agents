import EFXNPlusFive.CommonRivalForced

/-! Combine the physical quad-head confinement with the crossed-cone
payment of the K head. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O A B : I → Finset G} {C : Finset G} {rank : I → ℕ}
  {h u g a b z x y w q : G} {p t m i j k : I} {σ τ : Equiv.Perm I}

theorem Rivals.all_X_K_of
    (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
    (offK : ∀ l, Walk (XArrow v O A p t) i l → value v l {b,y,g} ≤ value v l (A l))
    (l : I) (lx : InX v O p t l) : value v l {b,y,g} ≤ value v l (A l) := by
  apply le_of_not_gt
  intro ask
  have bx : b ≠ x := R0.distinct_pt R0.bp R0.xt
  have gx : g ≠ x := (R0.distinct_tg R0.xt).symm
  have K : (insert b (Alt O t g z)).erase x = ({b,y,g} : Finset G) := by
    rw [R0.alt_eq,erase_insert_of_ne bx,erase_insert_of_ne gx,erase_insert (by simp [R0.xy])]
    ext e
    simp only [mem_insert,mem_singleton]
    tauto
  have member : x ∈ insert b (Alt O t g z) := by rw [R0.alt_eq];simp
  exact (offK l (R0.quad_confined lx member (K.symm ▸ ask))).not_gt ask

#print axioms Rivals.all_X_K_of
end EFXNPlusFive.CommonTopMenu
