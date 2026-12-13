import EFXNPlusFive.CommonRivalPaidK
import EFXNPlusFive.CommonRivalExclusions
import EFXNPlusFive.CommonRivalSponsor

/-! Actual crossed successor for the final two terminals. The second
supplier and its path survive the funded switch unchanged. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O A B V : I → Finset G} {C : Finset G} {rank : I → ℕ}
  {h u g a b z x y w q L : G} {p t m i j k d r l : I} {σ τ ρ : Equiv.Perm I}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem all_X_K (l : I) (lx : InX v O p t l) :
    value v l {b,y,g} ≤ value v l (A l) :=
  R0.all_X_K_of (fun _ => R0.cone_noK) l lx

structure CrossReady (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
    (V : I → Finset G) (ρ : Equiv.Perm I) (d r l : I) (L : G) : Prop where
  split : SplitSource v C O A p t m i j r w L
  turn : R0.Switch V ρ d
  right : InX v O p t l
  old_path : Walk (XArrow v O A p t) r l
  disjoint : ¬ Walk (XArrow v O A p t) i l
  now_path : Walk (XArrow v O V p t) r l
  strict : value v l (V l) < value v l {b,z,g}
  bare : V r = {L}
  price : ∀ j, j ≠ p → v j L ≤ value v j (V j)
  gear : ∀ n, Walk (XArrow v O V p t) d n → value v n {h,y} ≤ value v n (V n)

theorem cross_ready : ∃ V ρ d r l L, R0.CrossReady V ρ d r l L := by
  obtain ⟨r,L,cut⟩ := R0.cut
  obtain ⟨a',_,first,claim⟩ := R0.forced_J (fun _ => R0.cone_noK)
  obtain ⟨V,ρ,d,turn⟩ := R0.switch first claim
  obtain ⟨l,lx,way,out,ask⟩ := R0.crossed_path cut (fun _ => R0.swap.cone_noK)
    (fun _ => R0.cone_noJr)
  refine ⟨V,ρ,d,r,l,L,cut,turn,lx,way,out,Switch.carry R0 turn way out,?_,?_,?_,?_⟩
  · rwa [turn.stable l out]
  · exact (turn.stable r (fun path => out (path.trans way))).trans cut.bare
  · exact fun j jp => (cut.pay j jp).trans (turn.rise j)
  · exact fun k path => (R0.cone_fund_Hf cut (fun _ => R0.swap.cone_noK)
      (fun _ => R0.cone_noJr) k (turn.cone k path)).trans (turn.rise k)

end Rivals
#print axioms Rivals.cross_ready
end EFXNPlusFive.CommonTopMenu
