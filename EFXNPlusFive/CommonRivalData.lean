import EFXNPlusFive.CommonRivals

/-! Physical tickets and price guards for a pair of incomparable alternates. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

def InsideY (v : I → G → ℝ) (O : I → Finset G) (t m i : I) : Prop :=
  Home v O t i ∧ i ≠ t ∧ i ≠ m

def YArrow (v : I → G → ℝ) (O : I → Finset G) (t m i j : I) : Prop :=
  InsideY v O t m i ∧ InsideY v O t m j ∧ Arrow v O i j

def Leads (v : I → G → ℝ) (O : I → Finset G) (t m : I) (a u : G) (d : I) : Prop :=
  InsideY v O t m d ∧ ∃ l, InsideY v O t m l ∧ Walk (YArrow v O t m) d l ∧
    value v l (O l) < value v l {a,u}

structure Starting (v : I → G → ℝ) (O : I → Finset G) (t m : I) (a u : G) (d : I) (s : G) : Prop where
  path : Leads v O t m a u d
  held : O d = {s}
  gains : value v t (O t) < v t s
  privateR : ∀ k, Home v O t k → k ≠ t → v k s ≤ value v k (O k)

def ArmSet (O : I → Finset G) (t : I) (b g : G) : Finset G := insert b (insert g (O t))

def ArmPool (O : I → Finset G) (t : I) (b g z : G) : Finset G := insert b (Alt O t g z)

def PairBank (v : I → G → ℝ) (O : I → Finset G) (t : I) (b g : G) : Prop :=
  ∀ i r, r ∈ ArmSet O t b g → ∀ s ∈ ArmSet O t b g, value v i {r,s} ≤ value v i (O i)

structure SplitSource (v : I → G → ℝ) (C : Finset G) (O A : I → Finset G)
    (p t m i j s : I) (w L : G) : Prop where
  outside : InX v O p t s
  path : Walk (XArrow v O A p t) s j
  source : ∀ d, ¬ XArrow v O A p t d s
  sep : s ≠ i
  bare : A s = {L}
  free : L ∉ C
  pay : ∀ r, r ≠ p → v r L ≤ value v r (A r)
  cut : value v p (O p) < v p L ∨ v m w < v m L

structure Rivals.Protection
    (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j) : Prop where
  mixed : ∀ l, InX v O p t l → ∀ c ∈ O p, value v l {c,u} ≤ value v l (A l)
  labels : ∀ l, InX v O p t l → ∀ d, Leads v O t m a u d → value v l (O d) ≤ value v l (A l)
  other : ∀ l, Home v O t l → value v l {b,u} ≤ value v l (O l)
  he : Heads v m (insert u (O p)) (v m w)

end
end EFXNPlusFive.CommonTopMenu
