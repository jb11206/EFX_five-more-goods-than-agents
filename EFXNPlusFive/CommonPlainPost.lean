import EFXNPlusFive.CommonPlainSwap
import EFXNPlusFive.CommonPlainX
import EFXNPlusFive.CommonSmallArms
import EFXNPlusFive.CommonSwapRChoice
import EFXNPlusFive.CommonSwapFace

/-! Both winning orientations at an actual mixed placement. The full
old pair offers justify all non-central U prices. The t-only witness
discharges the last t price; no hypothesis on that price is imposed. -/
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

theorem plain_post (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g}) :
    ∃ a b q y w z B ρ V, SwapPost v C rank O p t m h u g a b q y w z B ρ V ∧
      (InsideHeads v O t (insert w {b,g,q}) ∨ InsideHeads v O t (insert y {b,g,q})) ∧
      (∀ l, InX v O p t l → value v l {b,q,w} ≤ value v l (O l)) ∧
      (∀ l, InX v O p t l → value v l {b,q,y} ≤ value v l (O l)) ∧
      (∀ f ∈ O t, Whole v O {b,f}) := by
  obtain ⟨a,b,q,y,w,z,B,ρ,table,mark,bg,bank,pairs⟩ := s.plain_swap_full hm hx bid
  have wx := table.old_X_l mark bank
  have yx := table.rev.old_X_l mark bank
  obtain ⟨j,tj,jp,jt,jm,ask⟩ := mark
  have small := table.small_arms jt jp ask table.mh pairs
  obtain ⟨V,post⟩ := table.seat (table.paid_small small tj jp jt jm ask)
  exact ⟨a,b,q,y,w,z,B,ρ,V,post,table.r_choice hx bid bg bank,wx,yx,bank⟩

theorem plain_facing (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g}) :
    ∃ a b q y w z B ρ V, SwapPost v C rank O p t m h u g a b q y w z B ρ V ∧
      Facing v O V p t m (ρ.symm p) h y (insert w {b,g,q}) ∧
      (∀ l, InX v O p t l → value v l {b,q,w} ≤ value v l (O l)) ∧
      (∀ f ∈ O t, Whole v O {b,f}) := by
  obtain ⟨a,b,q,y,w,z,B,ρ,V,post,good,wx,yx,bank⟩ := s.plain_post hm hx bid
  rcases post.face good with front|back
  · exact ⟨a,b,q,y,w,z,B,ρ,V,post,front,wx,bank⟩
  exact ⟨a,b,q,w,y,z,B,ρ,V,post.flip,back,yx,bank⟩

end TwoLow
end EFXNPlusFive.CommonTopMenu
