import EFXNPlusFive.CommonInnerFinal

/-! Upgrade the genuinely mounted mixed left receipt to M at its
actual slot, then clear only left cycles. The private first label
stays at p because nobody can strictly want it at the old floors. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G}
  {p t m : I} {rank : I → ℕ} {h u g c z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem upgrade_private (pose : Pose v O p t m {c,u} (O m) A σ)
    (cp : c ∈ O p) (hm : Home v O t m)
    (bare : A p = {z}) (zc : z ∉ C)
    (quiet : ∀ k, k ≠ p → v k z ≤ value v k (O k)) :
    ∃ B τ, Pose v O p t m (O m) (O m) B τ ∧ B p = {z} ∧ Rise v A B := by
  classical
  let D (i : I) := board O p t m (O m) (O t) (O m) (σ i)
  have eqOld (i : I) (off : σ i ≠ p) : D i = A i := by
    rw [pose.mounts]
    simp [D,board,off]
  have cpC := (s.paid.active p (by simp)).2 cp
  have benefit (i : I) (owns : σ i = p) :
      value v i (A i) ≤ value v i (D i) := by
    rw [pose.left owns]
    have eq : D i = {h,u} := by simp [D,board,owns,s.topPair]
    rw [eq]
    exact major_pair s.trial.nn s.hu (s.highest.best i c cpC)
  have rise (i : I) : value v i (A i) ≤ value v i (D i) := by
    by_cases owns : σ i = p
    · exact benefit i owns
    rw [eqOld i owns]
  have more : Advance v O D := by
    intro i
    by_cases owns : σ i = p
    · apply Or.inr
      rcases pose.more i with eq|strict
      · exact False.elim (s.market_ticket_new (P:={c,u}) (Or.inl ⟨c,cp,rfl⟩) i
          ((pose.left owns).symm.trans eq))
      exact strict.trans_le (rise i)
    rw [eqOld i owns]
    exact pose.more i
  have db : D p = {z} := by
    have np : σ p ≠ p := by
      intro e
      have a := pose.left e
      rw [bare] at a
      have size : (1 : ℕ) = 2 := by
        have cu : c ≠ u := fun eq => (distinct s.paid).2.1 (s.paid.unique p m c cp
          (by rw [s.topPair,eq]; simp))
        rw [← card_singleton z, a,card_pair cu]
      omega
    exact (eqOld p np).trans bare
  obtain ⟨ρ,rc,clear⟩ := settle v O t D
  have pinP : ρ p = p := by
    let i := ρ.symm p
    have ii : ρ i = p := ρ.apply_symm_apply p
    by_contra moved
    have ne : i ≠ p := fun e => moved (e ▸ ii)
    have take := (rc.2 i).resolve_left (fun e => ne (e.symm.trans ii))
    change value v i (D i) < value v i (D (ρ i)) at take
    rw [ii,db] at take
    have below := ((quiet i ne).trans (pose.rise i)).trans (rise i)
    exact not_lt_of_ge below (by simpa only [value,sum_singleton] using take)
  let B := D ∘ ρ
  refine ⟨B,ρ.trans σ,⟨rfl,rc.1.trans pose.frozen,?_,more.trans rc.more,clear⟩,?_,?_⟩
  · intro i hi
    change D (ρ i) = O i
    rw [rc.1 i hi,eqOld i ?_,pose.home i hi]
    intro eq
    have pout : ¬ Home v O t p := fun path =>
      (distinct s.paid).1 (s.psource.no_entry path).symm
    exact pout (eq ▸ (pose.frozen i hi).symm ▸ hi)
  · change D (ρ p) = {z}
    rwa [pinP]
  exact fun i => (rise i).trans (rc.rise i)

end TwoLow
#print axioms TwoLow.upgrade_private
end EFXNPlusFive.CommonTopMenu
