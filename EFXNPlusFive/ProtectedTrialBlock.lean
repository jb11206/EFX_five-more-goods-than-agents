import EFXNPlusFive.ProtectedHighBuyers

/-! Strict two- and three-path comparisons for the protected selector.
The literal packets and both actual spare labels remain explicit. -/
namespace EFXNPlusFive.Homogeneous
open Finset Quartet

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {B : I → Finset G} {ρ a b j t u w : I}
  {h c d : G} {p : I → ℕ}

theorem Optimal.ban2 (o : Optimal v C h ρ B p) (s : Deck v C h ρ B c d)
    (an : a ≠ ρ) (bn : b ≠ ρ) (tn : t ≠ ρ) (un : u ≠ ρ)
    (at' : Walk (Edge v ρ B) a t) (bu : Walk (Edge v ρ B) b u)
    (sep : ¬ Walk (Edge v ρ B) b t)
    {P Q : Finset G} {e f : G} (ep : e ∈ C) (fp : f ∈ C) (ef : e ≠ f)
    (hp : Packet C P) (hq : Packet C Q)
    (wp : value v t (B t) < value v t P) (wq : value v u (B u) < value v u Q)
    (bal : ∀ g, mark P g + mark Q g + bit e g + bit f g =
      mark (B a) g + mark (B b) g + bit c g + bit d g) : False := by
  obtain ⟨A,ok,pt,qu,keep,_⟩ := s.trial2 (o.clear s) an bn tn un at' bu sep
    ep fp ef hp hq (fun g hg => (s.paid t g hg).trans wp.le)
    (fun g hg => (s.paid u g hg).trans wq.le) bal
  refine o.pareto ok ?_ ⟨t,by simpa [pt] using wp⟩
  intro i
  by_cases it : i = t
  · subst i; simpa [pt] using wp.le
  by_cases iu : i = u
  · subst i; simpa [qu] using wq.le
  exact keep i it iu

theorem Optimal.ban3 (o : Optimal v C h ρ B p) (s : Deck v C h ρ B c d)
    (an : a ≠ ρ) (bn : b ≠ ρ) (jn : j ≠ ρ)
    (tn : t ≠ ρ) (un : u ≠ ρ) (wn : w ≠ ρ)
    (at' : Walk (Edge v ρ B) a t) (bu : Walk (Edge v ρ B) b u) (jw : Walk (Edge v ρ B) j w)
    (sab : Separated (Edge v ρ B) a t b u) (saj : Separated (Edge v ρ B) a t j w)
    (sbj : Separated (Edge v ρ B) b u j w)
    {P Q Y : Finset G} {e f : G} (ep : e ∈ C) (fp : f ∈ C) (ef : e ≠ f)
    (hp : Packet C P) (hq : Packet C Q) (hy : Packet C Y)
    (wp : value v t (B t) < value v t P) (wq : value v u (B u) < value v u Q)
    (wy : value v w (B w) < value v w Y)
    (bal : ∀ g, mark P g + mark Q g + mark Y g + bit e g + bit f g =
      mark (B a) g + mark (B b) g + mark (B j) g + bit c g + bit d g) : False := by
  obtain ⟨A,ok,pt,qu,yw,keep,_⟩ := s.trial3 (o.clear s) an bn jn tn un wn
    at' bu jw sab saj sbj ep fp ef hp hq hy
    (fun g hg => (s.paid t g hg).trans wp.le)
    (fun g hg => (s.paid u g hg).trans wq.le)
    (fun g hg => (s.paid w g hg).trans wy.le) bal
  refine o.pareto ok ?_ ⟨t,by simpa [pt] using wp⟩
  intro i
  by_cases it : i = t
  · subst i; simpa [pt] using wp.le
  by_cases iu : i = u
  · subst i; simpa [qu] using wq.le
  by_cases iw : i = w
  · subst i; simpa [yw] using wy.le
  exact keep i it iu iw

#print axioms Optimal.ban3
end EFXNPlusFive.Homogeneous
