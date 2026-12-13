import EFXNPlusFive.CommonRivalBare

/-! The four actual deletions from the expanded alternate. A strict
head purchase, after the nong and crossing heads have been paid, can
only concern the named crossed triple at the deposited cone. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O A B : I → Finset G} {C : Finset G} {rank : I → ℕ}
  {h u g c e a b z x y w q : G} {p t m i j k : I} {σ τ : Equiv.Perm I}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g c e k a b z x y w q A B σ τ i j)
include R0

theorem alt_eq : Alt O t g z = {g,x,y} := by
  unfold Alt
  rw [R0.tt,erase_insert (by simp [R0.zx,R0.zy])]

theorem outside_b : b ∉ O t := fun bt => (distinct R0.paid).1 (R0.paid.unique _ _ _ R0.bp bt)

theorem quad_heads_eq {f : G} (hf : f ∈ insert b (Alt O t g z)) :
    (insert b (Alt O t g z)).erase f = Alt O t g z ∨
    (insert b (Alt O t g z)).erase f = {b,x,y} ∨
    (insert b (Alt O t g z)).erase f = {b,y,g} ∨
    (insert b (Alt O t g z)).erase f = {b,x,g} := by
  have bg : b ≠ g := fun e => R0.spare.free p (e ▸ R0.bp)
  have bx : b ≠ x := fun e => R0.outside_b (e.symm ▸ R0.xt)
  have by' : b ≠ y := fun e => R0.outside_b (e.symm ▸ R0.yt)
  have gx : g ≠ x := fun e => R0.spare.free t (e.symm ▸ R0.xt)
  have gy : g ≠ y := fun e => R0.spare.free t (e.symm ▸ R0.yt)
  have xy := R0.xy
  rw [R0.alt_eq] at hf ⊢
  simp only [mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · left
    exact erase_insert (by simp [bg,bx,by'])
  · right;left
    rw [erase_insert_of_ne bg,erase_insert (by simp [gx,gy])]
  · right;right;left
    rw [erase_insert_of_ne bx,erase_insert_of_ne gx,erase_insert (by simp [xy])]
    ext a; simp only [mem_insert,mem_singleton];tauto
  right;right;right
  rw [erase_insert_of_ne by',erase_insert_of_ne gy,erase_insert_of_ne xy,erase_singleton,insert_empty_eq]
  ext a; simp only [mem_insert,mem_singleton];tauto

theorem force_cross_head
    (existsStrict : ∃ l, InX v O p t l ∧ ∃ f ∈ insert b (Alt O t g z),
      value v l (A l) < value v l ((insert b (Alt O t g z)).erase f))
    (inner : ∀ l, InX v O p t l → ∀ f ∈ insert b (Alt O t g z),
      value v l (A l) < value v l ((insert b (Alt O t g z)).erase f) →
      Walk (XArrow v O A p t) i l)
    (old : ∀ l, InX v O p t l → value v l {b,x,y} ≤ value v l (A l))
    (offK : ∀ l, Walk (XArrow v O A p t) i l → value v l {b,y,g} ≤ value v l (A l)) :
    ∃ l, InX v O p t l ∧ Walk (XArrow v O A p t) i l ∧
      value v l (A l) < value v l {b,x,g} := by
  obtain ⟨l,lx,f,hf,bid⟩ := existsStrict
  have path := inner l lx f hf bid
  rcases R0.quad_heads_eq hf with eq|eq|eq|eq
  · exact ((R0.paid_alt l).not_gt (eq ▸ bid)).elim
  · exact ((old l lx).not_gt (eq ▸ bid)).elim
  · exact ((offK l path).not_gt (eq ▸ bid)).elim
  exact ⟨l,lx,path,eq ▸ bid⟩

end Rivals
#print axioms Rivals.force_cross_head
end EFXNPlusFive.CommonTopMenu
