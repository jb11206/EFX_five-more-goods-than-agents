import EFXNPlusFive.CrossSupport

/-! The two singleton-support classes in the spare-anchor orientation.
The original pure receipt is retained at every inner row except s,p.
In particular the last cut can keep s vacant without projecting its
head bill onto s. -/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

structure Singles {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype G]
    (v : I → G → ℝ) (C S T : Finset G) (X : Finset I) (s p : I)
    (N : I → Finset G) (U D Y : Finset G) (z x y d l m a b c : G) : Prop where
  sides : Duet (jGraph v C S T) X p s
  newPair : D = {x,d}
  pool : Y = insert y {l,m}
  triple : U = {a,b,c}
  oldPair : N p = {x,y}
  oldPool : N s = insert d U
  left : Arm v C U X p {x,y}
  right : Arm v C U X s {d,l}
  charge : value v s U < value v s {d,l}
  leftHead : ∀ i ∈ X, Parallel (jGraph v C S T) X p i → Covers v C U i {b,c}
  rightHead : ∀ i ∈ X, Parallel (jGraph v C S T) X s i → Covers v C U i {a,c}
  leftOrder : ∀ i ∈ X, Parallel (jGraph v C S T) X p i → v i a < v i b
  rightOrder : ∀ i ∈ X, Parallel (jGraph v C S T) X s i → v i b < v i a
  mixA : ∀ i ∈ X, ∀ g ∈ Y, Below v C z i {a,g}
  mixB : ∀ i ∈ X, ∀ g ∈ Y, Below v C z i {b,g}
  large : ∀ i ∈ X, ∀ g ∈ Y, v i g < v i c
  spare : v p d < v p y
  original : ∃ H : I → Finset G, Seats H ((X.erase s).erase p) T ∧
      ∀ i ∈ X, ∀ g ∈ H i, N i = {g} ∧ Covers v C U i {g}
  first : ∀ i, i ≠ s → value v i {d,a} ≤ value v i (N i)
  second : ∀ i, i ≠ s → value v i {d,m} ≤ value v i (N i)
  initial : ∃ q ∉ X, N q = {l,m}

end EFXNPlusFive.FreeHole
