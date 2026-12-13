import EFXNPlusFive.BroadBoard

/-! Two-article menus. Each pattern retains a full physical sheet, so
different choices of arm ordering and of pad are permitted without
assuming that all colours or opposite arms were ever offered. -/
namespace EFXNPlusFive.Homogeneous.Broad
open Finset Quartet Exchange Single
open ProtectedStop (PairSource Sole CycleFrame Cycle PhysicalOffer Offered BroadFrame
  source_only three_charged_rows high_cone named_pair walk_away)

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}
  {D L : Finset I} {F H : I → ℝ} {U V A : I → Finset G} {S Z : Finset G}
  {σ : Equiv.Perm I} {α β : ℝ}

inductive Pattern (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (i k j : I) :
    Finset G → Finset G → Prop
  | KP {C : Finset G} {h c d u b x y f z : G} {p : I → ℕ} (s : Sheet v C h ρ B c d p i k j u b x y f z)
      : Pattern v ρ B i k j {f,c} {u,d}
  | TP {C : Finset G} {h c d u b x y f z : G} {p : I → ℕ} (s : Sheet v C h ρ B c d p i k j u b x y f z)
      : Pattern v ρ B i k j {x,y,b} {u,d}
  | TK {C : Finset G} {h c d u b x y f z : G} {p : I → ℕ} (s : Sheet v C h ρ B c d p i k j u b x y f z)
      (alt : Bid v ρ B {u,d} ∨ Bid v ρ B {z,d}) : Pattern v ρ B i k j {x,y,b} {f,c}
  | UP {C : Finset G} {h c d u b x y f z : G} {p : I → ℕ} (s : Sheet v C h ρ B c d p i k j u b x y f z)
      (alt : Bid v ρ B {f,c} ∨ Bid v ρ B {b,c}) : Pattern v ρ B i k j {x,y,z} {u,d}
  | SP {C : Finset G} {h c d u b x y f z : G} {p : I → ℕ} (s : Sheet v C h ρ B c d p i k j u b x y f z)
      (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) : Pattern v ρ B i k j {x,b,z} {u,d}
  | SK {C : Finset G} {h c d u b x y f z : G} {p : I → ℕ} (s : Sheet v C h ρ B c d p i k j u b x y f z)
      (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) : Pattern v ρ B i k j {x,b,z} {f,c}
  | TJ {C : Finset G} {h c d u b x y f z : G} {p : I → ℕ} (s : Sheet v C h ρ B c d p i k j u b x y f z)
      (via : Via v ρ B j {x,y,b}) : Pattern v ρ B i k j {x,y,b} {u,z}

def Legal (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (i k j : I)
    (R S : Finset G) : Prop :=
  Pattern v ρ B i k j R S ∨ Pattern v ρ B i k j S R

abbrev Admit (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (i k j : I) :=
  Licence v (rows ρ i) B k j (Legal v ρ B i k j)

abbrev Board (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (i k j : I) :=
  Market v (rows ρ i) ∅ B k j (Legal v ρ B i k j)


namespace Twin
variable (s : Twin v C h ρ B c d p i k j)
include s

theorem reverse (law : Admit v ρ B i k j R S) : Admit v ρ B i k j S R := by
  intro sale
  obtain ⟨U,shows,pay⟩ := sale.showing
  exact (law ((swap_pair shows s.kd s.jd s.kj).sold pay)).symm

theorem menu (m : Board v ρ B i k j U) :
    ∃ R S, Pattern v ρ B i k j R S ∧ Shown (rows ρ i) (pairBook B k j R S) U := by
  obtain ⟨_,R,S,legal,shows⟩ := m.max.1
  exact legal.elim (fun l => ⟨R,S,l,shows⟩)
    (fun l => ⟨S,R,l,swap_pair shows s.kd s.jd s.kj⟩)

end Twin


namespace Sheet
variable (s : Sheet v C h ρ B c d p i k j u b x y f z)
include s

theorem allowKP :
    Admit v ρ B i k j {f,c} {u,d} :=
  fun _ => Or.inl (.KP s)

theorem allowTP :
    Admit v ρ B i k j {x,y,b} {u,d} :=
  fun _ => Or.inl (.TP s)

theorem allowTK (alt : Bid v ρ B {u,d} ∨ Bid v ρ B {z,d}) :
    Admit v ρ B i k j {x,y,b} {f,c} :=
  fun _ => Or.inl (.TK s alt)

theorem allowUP (alt : Bid v ρ B {f,c} ∨ Bid v ρ B {b,c}) :
    Admit v ρ B i k j {x,y,z} {u,d} :=
  fun _ => Or.inl (.UP s alt)

theorem allowSP (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Admit v ρ B i k j {x,b,z} {u,d} :=
  fun _ => Or.inl (.SP s up fk)

theorem allowSK (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Admit v ρ B i k j {x,b,z} {f,c} :=
  fun _ => Or.inl (.SK s up fk)

theorem allowTJ (via : Via v ρ B j {x,y,b}) :
    Admit v ρ B i k j {x,y,b} {u,z} :=
  fun _ => Or.inl (.TJ s via)

theorem allowUK : Admit v ρ B i k j {x,y,z} {f,c} :=
  fun sale => (s.impossible_k s.novelU s.novelK s.onlyU s.onlyK sale).elim

theorem allowJK (via : Via v ρ B j {x,y,b}) : Admit v ρ B i k j {u,z} {f,c} :=
  fun sale => (s.impossible_k s.novelJ s.novelK (s.onlyJ via) s.onlyK sale).elim

theorem allowKK : Admit v ρ B i k j {z,d} {f,c} :=
  fun sale => (s.impossible_k s.other.flip.novelK s.novelK
    s.other.flip.onlyK s.onlyK sale).elim

theorem allowPP (ob : Offered v ρ B c d i b) : Admit v ρ B i k j {b,c} {u,d} :=
  fun sale => (s.impossible_j (s.pivot ob).flip.novelP s.novelP
    (s.pivot ob).flip.onlyP s.onlyP sale).elim

theorem start (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    ∃ U, Board v ρ B i k j U :=
  market_exists (empty_subset _) s.kd s.jd s.kj (s.allowKP (s.purchase up fk)) (s.purchase up fk)


end Sheet
end EFXNPlusFive.Homogeneous.Broad
