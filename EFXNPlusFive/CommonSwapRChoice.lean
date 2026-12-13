import EFXNPlusFive.CommonSwapRBank
import EFXNPlusFive.CommonPlainLow

/-! At least one choice of the omitted terminal index has its actual
four-label ticket's entire old R head bank. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O B : I → Finset G} {C : Finset G}
  {p t m i : I} {rank : I → ℕ} {h u g a b f x y w z : G} {ρ : Equiv.Perm I}

theorem SwapTable.r_choice
    (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
    (ft : f ∈ O t) (bid : value v i (O i) < value v i {f,g})
    (bg : Whole v O {b,g}) (bank : ∀ q ∈ O t, Whole v O {b,q}) :
    (∀ l, Home v O t l → Heads v l (insert w {b,g,x}) (value v l (O l))) ∨
      (∀ l, Home v O t l → Heads v l (insert y {b,g,x}) (value v l (O l))) := by
  classical
  have low := (s.toTwoLow.plain_low_pg s.hm ft bid).le
  obtain ⟨k,hk,mix⟩ := s.gate
  have ab : a ≠ b := fun eq => by
    have pair := s.pair
    rw [s.ab,eq,insert_eq_of_mem (mem_singleton_self _),card_singleton] at pair
    contradiction
  have tri : O t = {x,y,w} := (insert_erase s.label).symm.trans (congrArg (insert x) s.yz)
  have yx : y ≠ x := (mem_erase.mp s.ye).1
  have wx : w ≠ x := (mem_erase.mp s.we).1
  have Y : insert b (insert g ((O t).erase y)) = (insert w {b,g,x} : Finset G) := by
    rw [tri,erase_insert_of_ne yx.symm,erase_insert (by simp [s.yw])]
    ext c
    simp only [mem_insert,mem_singleton]
    tauto
  have W : insert b (insert g ((O t).erase w)) = (insert y {b,g,x} : Finset G) := by
    rw [tri,erase_insert_of_ne wx.symm,erase_insert_of_ne s.yw,erase_singleton,insert_empty_eq]
    ext c
    simp only [mem_insert,mem_singleton]
    tauto
  by_cases e : f = y
  · have fw : f ∈ (O t).erase w := mem_erase.mpr ⟨e ▸ s.yw,ft⟩
    right
    rw [← W]
    exact s.toTwoLow.swapped_r_bank s.hm s.ab ab hk mix bank bg low s.wt fw bid
  have fy : f ∈ (O t).erase y := mem_erase.mpr ⟨e,ft⟩
  left
  rw [← Y]
  exact s.toTwoLow.swapped_r_bank s.hm s.ab ab hk mix bank bg low s.yt fy bid

#print axioms SwapTable.r_choice
end EFXNPlusFive.CommonTopMenu
