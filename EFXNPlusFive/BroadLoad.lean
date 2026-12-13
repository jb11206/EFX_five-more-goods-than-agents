import EFXNPlusFive.BroadLegal

/-! A physical overload. Raising the replacement price against a single
lost article works with arbitrary floors. The recombination uses Hall,
so the displaced old singleton can itself have been on either path. -/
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


def Served (v : I → G → ℝ) (D : Finset I) (A : I → Finset G)
    (pay : I → ℝ → Prop) := ∃ F, Sold v D F A ∧ ∀ a ∈ D, pay a (F a)

theorem serve_change {pay : I → ℝ → Prop}
    (sold : Sold v D F A) (old_ok : ∀ a ∈ D, pay a (F a))
    (low : Sold v D H U) (rd : r ∈ D) (leaves : ∀ a ∈ D, a ≠ r → U a = A a)
    (new_ok : ∀ a ∈ D, pay a (max (H a) (value v a (U r)))) :
    Served v D U pay := by
  let W := fun a => min (F a) (max (H a) (value v a (U r)))
  have base : Sold v D W A := sold.mono (fun _ _ => min_le_left _ _)
  refine ⟨W,base.raise low rd leaves ?_,?_⟩
  · intro a _ gt
    have le : W a ≤ max (H a) (value v a (U r)) := min_le_right _ _
    exact (le_max_iff.mp le).resolve_left (not_le_of_gt gt)
  · intro a ad
    unfold W
    cases min_choice (F a) (max (H a) (value v a (U r))) with
    | inl e => rw [e]; exact old_ok a ad
    | inr e => rw [e]; exact new_ok a ad

def Four (v : I → G → ℝ) (R S T Z : Finset G) (a : I) (α : ℝ) :=
  Face v a α R ∧ Face v a α S ∧ Face v a α T ∧ Face v a α Z

structure Load (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I) (B : I → Finset G)
    (c d : G) (p : I → ℕ) (i k j r : I) (q l : G) (R S T : Finset G) : Prop
    extends Twin v C h ρ B c d p i k j where
  rd : r ∈ rows ρ i
  rk : r ≠ k
  rj : r ≠ j
  rq : B r = {q}
  lC : l ∈ C
  lh : l ≠ h
  firstPaid : Covered v ρ B h i R
  secondPaid : Covered v ρ B h i S
  thirdPaid : Covered v ρ B h i T
  supply : ∀ g, mark R g + mark S g + mark T g + bit l g =
    mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g
  sale : Sold v (rows ρ i) (fun a => max (old v B a) (v a q)) (extra B k j r R S T)


namespace Load
variable (s : Load v C h ρ B c d p i k j r q l R S T)
include s

theorem ql : q ≠ l := fun e =>
  s.difference s.rd s.rk s.rj s.lC (by simp [s.rq,e])

theorem swap : Load v C h ρ B c d p i k j r q l S R T := by
  refine ⟨s.toTwin,s.rd,s.rk,s.rj,s.rq,s.lC,s.lh,s.secondPaid,s.firstPaid,s.thirdPaid,?_,?_⟩
  · intro g; have := s.supply g; omega
  apply s.sale.permute (Within.swap s.kd s.jd)
  intro a _
  by_cases ak : a = k
  · subst a; simp [extra,pairBook,s.rk.symm,s.rj.symm,s.kj]
  by_cases aj : a = j
  · subst a; simp [extra,pairBook,s.rk.symm,s.rj.symm,s.kj]
  rw [Equiv.swap_apply_of_ne_of_ne ak aj]
  by_cases ar : a = r
  · simp [extra,ar]
  simp [extra,pairBook,ar,ak,aj]

theorem tail : Load v C h ρ B c d p i k j r q l R T S := by
  refine ⟨s.toTwin,s.rd,s.rk,s.rj,s.rq,s.lC,s.lh,s.firstPaid,s.thirdPaid,s.secondPaid,?_,?_⟩
  · intro g; have := s.supply g; omega
  apply s.sale.permute (Within.swap s.jd s.rd)
  intro a _
  by_cases aj : a = j
  · subst a; simp [extra,s.rj.symm]
  by_cases ar : a = r
  · subst a; simp [extra,s.rj.symm]
  rw [Equiv.swap_apply_of_ne_of_ne aj ar]
  simp [extra,pairBook,ar,aj]

theorem cycle : Load v C h ρ B c d p i k j r q l S T R := s.swap.tail

theorem base : Sold v (rows ρ i) (old v B) (extra B k j r R S T) :=
  s.sale.mono (fun _ _ => le_max_left _ _)

theorem bid (nov : Novel B ρ i R) : Bid v ρ B R := by
  obtain ⟨U,shown,pay⟩ := s.base.showing
  have eq : extra B k j r R S T k = R := by simp [extra,s.rk.symm,s.kj]
  exact eq ▸ s.buyer_at shown pay s.kd (eq.symm ▸ nov)

theorem direction (nr : Novel B ρ i R) (ns : Novel B ρ i S) (nt : Novel B ρ i T)
    (os : Only v ρ B k S) (ot : Only v ρ B k T) : Via v ρ B j R := by
  obtain ⟨σ,fix,pay⟩ := s.base
  have chain : Chains (Edge v ρ B) (rows ρ i) {k,j,r} σ := by
    refine chains_of_sale s.deck s.gen (by simp) ?_ fix pay
    intro a _ na
    simp only [mem_insert,mem_singleton,not_or] at na
    simp [extra,pairBook,na.1,na.2.1,na.2.2]
  have each {Z : Finset G} (a : I) (ad : a ∈ rows ρ i) (path : Walk (Edge v ρ B) j (σ.symm a))
      (eq : extra B k j r R S T a = Z) (nov : Novel B ρ i Z) : Via v ρ B j Z := by
    have td := fix.symm.mem ad
    have le := pay _ td
    rw [σ.apply_symm_apply,eq] at le
    exact ⟨_,⟨(mem_rows.mp td).1,lt_of_le_of_ne le (fun e => nov _ td (s.gen _ e))⟩,path⟩
  obtain ⟨a,am,_,path⟩ := chain.initial s.jd (by simp) s.clear
  simp only [mem_insert,mem_singleton] at am
  rcases am with rfl|rfl|rfl
  · exact each _ s.kd path (by simp [extra,s.rk.symm,s.kj]) nr
  · exact (os.ban s.srcJ s.kj.symm (each _ s.jd path (by simp [extra,s.rj.symm]) ns)).elim
  · exact (ot.ban s.srcJ s.kj.symm (each _ s.rd path (by simp [extra]) nt)).elim

end Load
end EFXNPlusFive.Homogeneous.Broad
