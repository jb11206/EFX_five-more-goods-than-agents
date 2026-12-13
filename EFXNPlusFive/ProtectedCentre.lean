import EFXNPlusFive.ProtectedSpokes

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous
open Finset PaidFour Quartet ProtectedStop
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P D : Finset I} {B : I → Finset G}
  {h c d x y : G} {ρ i j r t : I} {p : I → ℕ}


variable {a b u : I} {q : G} {R T : Finset G}


variable {l m n f g : G} {w : I}


variable {M : Finset I} {A U : I → Finset G} {e k : G} {p' : I → ℕ}


variable {z α β : G} 

namespace Round

variable (s : Round v C D h ρ M U b a t B c d x y p)
  (rs : Round v C D h ρ M U a b u A e k f g p')
  (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
  (gen : ∀ i, Function.Injective (value v i))
  (all : Rounds v C D h ρ M U)

include s in
theorem six_stock (i : G) :
    mark (SixPool C M U) i = mark (B b) i + mark (B a) i + bit c i + bit d i := by
  have sum : mark (SixPool C M U) i = mark (B b) i + mark (SixPool C M U \ B b) i := by
    by_cases ib : i ∈ B b
    · simp [mark,ib,s.poolB ib]
    · simp [mark,ib]
  rw [sum,s.rest_stock]
  omega

include s nn no in
theorem two_quiet (quiet : Quiet v ρ B a c)
    (ea : B a = {q,α}) (βp : β = c ∨ β = d) :
    v ρ h ≤ value v ρ {q,α,β} ∧ Safe v (cost v ρ B {q,α,β}) {q,α,β} := by
  have qa := pair_ne s.ab_two ea
  have qin : q ∈ B a := by simp [ea]
  have ain : α ∈ B a := by simp [ea]
  have less (i : G) (ia : i ∈ B a) : i ≠ β :=
    βp.elim (fun bc => bc.symm ▸ s.deck.apart ia) (fun bd => bd.symm ▸ s.deck.flip.apart ia)
  have dear := (s.quiet_cost nn no ea qa quiet).1
  rw [ea] at dear
  have hi (i : G) (ia : i ∈ B a) (j : I) (jn : j ≠ ρ) :
      value v j {i,β} ≤ value v j (B j) := by
    rcases βp with rfl|rfl
    · exact quiet _ ia _ jn
    · exact s.quiet_d nn no ia jn
  constructor
  · exact (in_packet nn ρ (show h ∈ ({h,d} : Finset G) by simp)).trans
      (dear.le.trans (v_mono v nn ρ (pair_subset (by simp) (by simp))))
  apply safe_three qa (less _ qin) (less _ ain)
  · exact lift_cost (v_mono v nn ρ (pair_subset (by simp) (by simp)))
      (by rw [← ea]; exact source_pays s.srcA s.an)
  · exact lift_cost (v_mono v nn ρ (pair_subset (by simp) (by simp))) (hi _ qin)
  · exact lift_cost (v_mono v nn ρ (pair_subset (by simp) (by simp))) (hi _ ain)

include s rs nn no gen all in
theorem centre_exit (eb : B b = {l,z}) (ea : A a = {q,z}) (lq : l ≠ q)
    (tl : Top v C b l) (tz : Top v C a z) : False := by
  have zb : z ∈ B b := by simp [eb]
  have za : z ∈ A a := by simp [ea]
  have qa : q ∈ A a := by simp [ea]
  have quiet := s.quiet_of_shared nn no all s.am s.ab tz zb
  have aq := s.centre_hold rs nn gen eb ea lq tl tz
  have bl := rs.leaf_hold s gen ea eb lq.symm tl
  obtain ⟨α,qα,ba⟩ := pair_mate s.ab_two aq
  obtain ⟨β,lβ,ab⟩ := pair_mate rs.ab_two bl
  have um := rs.buyer_fixed nn no gen all tl bl
  have fz := rs.arm_is_top nn no gen um tz
  have eα := s.centre_pad rs nn no um fz eb ba tl bl qa
  have βb : β ∈ A b := by simp [ab]
  have αβ : α ≠ β := eα ▸ (rs.deck.apart βb).symm
  have qβ := rs.deck.no_cross rs.ab.symm qa βb
  have zβ := rs.deck.no_cross rs.ab.symm za βb
  have βp : β = c ∨ β = d := by
    rcases (s.six_iff β).mp (rs.poolA βb) with h₁|h₂|h₃
    · simp [ba,qβ.symm,αβ.symm] at h₁
    · simp [eb,lβ.symm,zβ.symm] at h₂
    · exact h₃
  obtain ⟨hr,heads⟩ := s.two_quiet nn no quiet ba βp
  have lz := pair_ne s.bb_two eb
  apply no
  refine rs.transfer_shift s nn no all s.bn s.bd
    (show Walk (Edge v ρ B) b b from .refl)
    (fun hb => s.ab (source_only s.srcB hb))
    hr (show value v b (B b) ≤ value v b {l,z} by rw [eb]) ?_ heads
    (s.deck.safe_pair hr tl.1 tz.1 lz)
  intro i
  rw [← s.six_stock,rs.six_stock,ea,ab,eα,mark_three qα qβ αβ,mark_two lz,
    mark_two (pair_ne rs.bb_two ea),mark_two lβ]
  omega

end Round
end
#print axioms Round.six_stock
#print axioms Round.two_quiet
#print axioms Round.centre_exit
end EFXNPlusFive.Homogeneous
