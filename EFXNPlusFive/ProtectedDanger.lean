import EFXNPlusFive.ProtectedCross
import EFXNPlusFive.ProtectedNeighbour

/-! A low root forces two genuinely wanted neighbouring cross pairs.
An entirely paid adjacent triple would admit the checked literal
paid-neighbour return. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet CommonTopRepair

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {ρ a b j : I} {B : I → Finset G}
variable {h c d : G} {p : I → ℕ}

set_option maxHeartbeats 650000 in
/-- Rotate the actual set of arms, not the valuation table. If the two
adjacent paid triples could be watched at every observer, one of the
explicit paid-neighbour returns would complete. -/
theorem cross_need (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    {u z x y v' q : G} (aB : B a = {u,z}) (bB : B b = {x,y}) (jB : B j = {v',q})
    (uz : u ≠ z) (xy : x ≠ y) (vq : v' ≠ q)
    (top : Top v C a u)
    {tA tB tJ tD : I} (an : tA ≠ ρ) (bn : tB ≠ ρ) (jn : tJ ≠ ρ) (dn : tD ≠ ρ)
    (pa : Walk (Edge v ρ B) a tA) (pb : Walk (Edge v ρ B) b tB)
    (pj : Walk (Edge v ρ B) j tJ) (pd : Walk (Edge v ρ B) j tD)
    (reqA : Request v B c x b tA) (reqB : Request v B c v' j tB)
    (reqJ : Request v B c u a tJ) (reqD : Request v B d u a tD)
    (gb : Heads v a {x,y,z} (v a u)) (gj : Heads v a {v',q,z} (v a u)) :
    (∃ r, r ≠ ρ ∧ value v r (B r) < value v r {z,x}) ∧
    (∃ r, r ≠ ρ ∧ value v r (B r) < value v r {z,v'}) := by
  have ha := (tri false).1.1
  have hb := (tri false).2.1.1
  have hj := (tri false).2.2.1
  have zx := s.no_cross ab (show z ∈ B a by simp [aB]) (show x ∈ B b by simp [bB])
  have zy := s.no_cross ab (show z ∈ B a by simp [aB]) (show y ∈ B b by simp [bB])
  have zv := s.no_cross aj (show z ∈ B a by simp [aB]) (show v' ∈ B j by simp [jB])
  have zq := s.no_cross aj (show z ∈ B a by simp [aB]) (show q ∈ B j by simp [jB])
  have payB := forward_mate_paid s o pr nn no hc tri ab aj bj aB
    (show B b = {y,x} by rw [bB,pair_comm]) uz xy.symm an jn pa pj reqA reqJ
  have payJ := backward_mate_paid s o pr nn no hc tri ab aj bj aB
    (show B j = {q,v'} by rw [jB,pair_comm]) uz vq.symm bn jn pb pj reqB reqJ
  constructor
  · by_contra! h
    apply no
    refine paid_neighbour s o pr nn no hc tri ab aj bj aB bB jB uz xy vq top
      dn bn pd pb reqD reqB true gb ?_
    intro i inr _ e he
    simp only [Bool.true_eq,ite_true,mem_insert,mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl
    · simpa [xy,zx.symm,pair_comm] using payB i inr
    · simpa [erase_insert_of_ne xy,zy.symm,pair_comm] using h i inr
    · simpa [erase_insert_of_ne zx.symm,erase_insert_of_ne zy.symm,bB] using
        source_pays hb.2.1 hb.1 i inr
  · by_contra! h
    apply no
    refine paid_neighbour s o pr nn no hc tri ab aj bj aB bB jB uz xy vq top
      dn bn pd pb reqD reqB false gj ?_
    intro i inr _ e he
    simp only [Bool.false_eq_true,ite_false,mem_insert,mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl
    · simpa [vq,zv.symm,pair_comm] using payJ i inr
    · simpa [erase_insert_of_ne vq,zq.symm,pair_comm] using h i inr
    · simpa [erase_insert_of_ne zv.symm,erase_insert_of_ne zq.symm,jB] using
        source_pays hj.2.1 hj.1 i inr

#print axioms cross_need
end EFXNPlusFive.Homogeneous.ProtectedStop
