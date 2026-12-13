import EFXNPlusFive.CommonRivals

/-! A strict exterior head request outside the original deposited
ticket's cone has a genuine paid bare source, with an actual path in
X excluding the private p singleton. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C R : Finset G} {rank : I → ℕ}
  {h u g c e z w : G} {p t m i j k : I} {σ : Equiv.Perm I}

namespace Deposit
variable (D : Deposit v C rank O p t m h u g c e k z w A σ)
include D

theorem to_x_route {q l : I} (qx : InX v O p t q) (path : Walk (Away v O t A) q l) :
    InX v O p t l ∧ Walk (XArrow v O A p t) q l := by
  induction path with
  | refl => exact ⟨qx,.refl⟩
  | @tail l r _ ed ih =>
    have rp : r ≠ p := by
      intro eq
      have bid : value v l (A l) < value v l (A r) := ed.2.2
      rw [eq,D.bare,show value v l {w} = v l w by simp [value]] at bid
      exact (D.current l).not_gt bid
    exact ⟨⟨rp,ed.2.1⟩,ih.2.tail ⟨ih.1,⟨rp,ed.2.1⟩,ed.2.2⟩⟩

theorem x_bare_source (si : σ i = p) (jx : InX v O p t j)
    (out : ¬ Walk (XArrow v O A p t) i j) :
    ∃ r q, InX v O p t r ∧ r ≠ i ∧ q ∉ C ∧ A r = {q} ∧
      (∀ l, l ≠ p → value v l {q} ≤ value v l (A l)) ∧ Walk (XArrow v O A p t) r j ∧
      ¬ Walk (XArrow v O A p t) i r := by
  classical
  have clear : Clear (XArrow v O A p t) := by
    intro S ne
    obtain ⟨r,rs,src⟩ := D.pose.clear S ne
    exact ⟨r,rs,fun j js ed => src j js ⟨ed.1.2,ed.2.1.2,ed.2.2⟩⟩
  obtain ⟨r,src,route⟩ := source_path clear j
  have rx : InX v O p t r := by
    clear out
    induction route with
    | refl => exact jx
    | @tail j' l _ ed ih => exact ih ed.1
  have rp : r ≠ p := rx.1
  have ri : r ≠ i := fun eq => out (eq ▸ route)
  have np : σ r ≠ p := fun eq => ri (σ.injective (eq.trans si.symm))
  have nm : σ r ≠ m := fun eq => (D.pose.frozen.out rx.2) (eq.symm ▸ D.inside)
  obtain ⟨q,qc,stock⟩ := D.pose.aside_mem D.paid rx.2 np nm
  have outside (l : I) (lx : InX v O p t l) : value v l {q} ≤ value v l (A l) :=
    le_of_not_gt (fun bid => src l ⟨lx,rx,by show value v l (A l) < value v l (A r); rw [stock];exact bid⟩)
  have bare := D.pose.aside np nm
  have bareOld : O (σ r) = {q} := bare.symm.trans stock
  have home (l : I) (lh : Home v O t l) : value v l {q} ≤ value v l (A l) := by
    rw [← bareOld,D.pose.home l lh]
    exact le_of_not_gt fun bid => (D.pose.frozen.out rx.2) (lh.tail bid)
  exact ⟨r,q,rx,ri,qc,stock,fun l lp =>
    if lh : Home v O t l then home l lh else outside l ⟨lp,lh⟩,
    route,fun walk => out (walk.trans route)⟩

end Deposit
#print axioms Deposit.x_bare_source
end EFXNPlusFive.CommonTopMenu
