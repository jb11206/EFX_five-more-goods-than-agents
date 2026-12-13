import EFXNPlusFive.HighCycleAncestor

/-! Exhaustive all-high cycle split. Two or three single-pivot slots
enter the same checked market interface. In the other alternative
both neighbouring slots k and j have two offered arms. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet
set_option linter.unusedSectionVars false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t a w : I} {B : I → Finset G}
  {h c d u b x y f z g l m q : G} {T R P Q Y : Finset G} {p : I → ℕ}

open Single

def ArenaCase (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I) (B : I → Finset G)
    (c d : G) (p : I → ℕ) : Prop :=
  ∃ i k j u b x y f z, Arena v C ρ B h c d p i k j u b x y f z

def BroadCase (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I) (B : I → Finset G)
    (c d : G) (p : I → ℕ) : Prop :=
  ∃ i k j u b x y f z, BroadFrame v C h ρ B c d p i k j u b x y f z ∧ ¬Sole v ρ B c d j

namespace CycleFrame
variable (s : CycleFrame v C h ρ B c d p i k j)
  (gen : ∀ r, Function.Injective (value v r))
  (hi : Top v C i h) (hk : Top v C k h) (hj : Top v C j h)
include s gen hi hk hj

theorem middle_broad (bk : ¬Sole v ρ B c d k) :
    ∃ u b x y f z, BroadFrame v C h ρ B c d p i k j u b x y f z := by
  obtain ⟨u,t,au⟩ := s.rotate.rotate.flip.offer
  obtain ⟨f,w,af⟩ := s.rotate.offer
  obtain ⟨b,_,Xi⟩ := named_pair s.first au.req.1
  obtain ⟨z,_,Xj⟩ := named_pair s.last af.req.1
  obtain ⟨x,y,_,Xk⟩ := card_eq_two.mp s.middle.2.2
  exact ⟨u,b,x,y,f,z,s,Xi,Xk,Xj,hi,hk,hj,gen,bk,⟨t,au⟩,⟨w,af⟩⟩

theorem two_sole (si : Sole v ρ B c d i) (sj : Sole v ρ B c d j) :
    ArenaCase v C h ρ B c d p := by
  by_cases sk : Sole v ρ B c d k
  · obtain ⟨i',k',j',u',b',x',y',f',z',sel,high,guard⟩ :=
      s.single_selection gen hi hk hj si sk sj
    exact ⟨i',k',j',u',b',x',y',f',z',sel.arena guard.le (Or.inl high)⟩
  obtain ⟨u,b,x,y,f,z,sel⟩ := s.middle_broad gen hi hk hj sk
  exact ⟨i,k,j,u,b,x,y,f,z,sel.arena si sj⟩

theorem two_broad (bk : ¬Sole v ρ B c d k) (bj : ¬Sole v ρ B c d j) :
    BroadCase v C h ρ B c d p := by
  obtain ⟨u,b,x,y,f,z,sel⟩ := s.middle_broad gen hi hk hj bk
  exact ⟨i,k,j,u,b,x,y,f,z,sel,bj⟩

theorem dispatch : ArenaCase v C h ρ B c d p ∨ BroadCase v C h ρ B c d p := by
  by_cases si : Sole v ρ B c d i
  · by_cases sk : Sole v ρ B c d k
    · exact Or.inl (s.rotate.two_sole gen hk hj hi sk si)
    by_cases sj : Sole v ρ B c d j
    · exact Or.inl (s.two_sole gen hi hk hj si sj)
    · exact Or.inr (s.two_broad gen hi hk hj sk sj)
  by_cases sk : Sole v ρ B c d k
  · by_cases sj : Sole v ρ B c d j
    · exact Or.inl (s.rotate.rotate.two_sole gen hj hi hk sj sk)
    · exact Or.inr (s.rotate.two_broad gen hk hj hi sj si)
  · exact Or.inr (s.rotate.rotate.two_broad gen hj hi hk si sk)

end CycleFrame
end EFXNPlusFive.Homogeneous.ProtectedStop
