import EFXNPlusFive.CommonJoint

/-!
# Last-priority comparisons at a temporary receipt [903]

A comparison may lower the last row, but it must leave the physical
domain intact. Every other row then remains Pareto maximal, even if the
next comparison moves the last row a second time. In particular, a sole
active source other than the last row is impossible with a positive pad.
-/
namespace EFXNPlusFive.CommonJoint
open Finset Early CommonTopRepair
open EFXNPlusFive.Quartet (Clear Walk)
variable {I G : Type*} [DecidableEq G] {v : I → G → ℝ} {C : Finset G}
  {P : Finset I} {B : I → Finset G} {d : I} {rank : I → ℕ}

structure Debt (v : I → G → ℝ) (C : Finset G) (P : Finset I)
    (B : I → Finset G) (d : I) : Prop where
  paid : PaidThree v C P B
  noGain : ∀ Q : I → Finset G, Joint v C Q →
    (∀ i, i ≠ d → value v i (B i) ≤ value v i (Q i)) →
    (∃ i, i ≠ d ∧ value v i (B i) < value v i (Q i)) → False

omit [DecidableEq G] in
theorem Selected.debt (s : Selected v C rank P B)
    (last : ∀ i, rank i ≤ rank d) {Q : I → Finset G} {A : Finset I}
    (new : PaidThree v C A Q)
    (gain : ∀ i, i ≠ d → value v i (B i) ≤ value v i (Q i)) :
    Debt v C A Q d := by
  refine ⟨new,?_⟩
  intro R hr change strict
  obtain ⟨i,hi,hg⟩ := strict
  exact s.forbid_last hr last (fun j hj => (gain j hj).trans (change j hj))
    ⟨i,hi,(gain i hi).trans_lt hg⟩

namespace Debt
variable (s : Debt v C P B d)
include s

theorem comparison (Q : I → Finset G) (k : Deck C P Q)
    (guard : ∀ j, Guarded v B (Q j)) (σ : Equiv.Perm I)
    (gain : ∀ i, value v i (B i) ≤ value v i (Q (σ i))) :
    Joint v C (fun i => Q (σ i)) := by
  refine ⟨_,(k.permute σ).paid (fun i x hx => (s.paid.paid i x hx).trans (gain i)) ?_⟩
  exact fun i j z hz => (guard _ i z hz).trans (gain i)

variable [Fintype I]

/-- A nontrivial strict rotation always improves a non-last row, even
if the first witness to nontriviality happened to be the last row. -/
theorem clear : Clear (Arc v B) := by
  apply Quartet.clear_of_no_rotation
  intro σ hσ hw
  have gain (i : I) : value v i (B i) ≤ value v i (B (σ i)) := by
    rcases hσ i with he|he
    · rw [he]
    exact le_of_lt he
  apply s.noGain _ (s.comparison B (deck s.paid) (fun j i => s.paid.efx i j) σ gain)
    (fun i _ => gain i)
  obtain ⟨i,hi⟩ := hw
  by_cases eq : i = d
  · subst i
    have moved : σ d ≠ d := by
      intro e
      change value v d (B d) < value v d (B (σ d)) at hi
      rw [e] at hi
      exact lt_irrefl _ hi
    have ne : σ.symm d ≠ d := fun e => moved ((congrArg σ e).symm.trans (σ.apply_symm_apply d))
    refine ⟨σ.symm d,ne,(hσ (σ.symm d)).resolve_left ?_⟩
    intro e
    exact ne (e.symm.trans (σ.apply_symm_apply d))
  exact ⟨i,eq,hi⟩

variable [DecidableEq I]

/-- Work in the temporary receipts throughout the second append. A
failed head is priced anew. Shifting to a minimum strict claimant gives
a strict improvement at the source itself, not just at the terminal. -/
theorem single_source_impossible (nn : ∀ i z, 0 ≤ v i z)
    {j : I} (hj : j ∈ P) (jd : j ≠ d) (only : ∀ r, Source v B r → r = j)
    {y : G} (hy : y ∈ C) (yf : ∀ i, y ∉ B i) (pos : 0 < v j y) : False := by
  have reach (i : I) : Walk (Arc v B) j i := by
    obtain ⟨r,hr,path⟩ := Quartet.source_path s.clear i
    exact (only r ((source_iff r).mpr hr)) ▸ path
  have src : Source v B j := by
    obtain ⟨r,hr,_⟩ := Quartet.source_path s.clear j
    have h := (source_iff r).mpr hr
    exact (only r h) ▸ h
  obtain ⟨T,k,sub,size,guard,want⟩ :
      ∃ (T : Finset G) (k : I), T ⊆ insert y (B j) ∧ 2 ≤ T.card ∧
        Guarded v B T ∧ value v k (B k) < value v k T := by
    by_cases ok : Guarded v B (insert y (B j))
    · refine ⟨insert y (B j),j,Subset.refl _,(s.paid.active _ hj).1.trans
        (card_le_card (subset_insert _ _)),ok,?_⟩
      simp only [value,sum_insert (yf j)]
      exact lt_add_of_pos_left _ pos
    obtain ⟨T,k,req⟩ := request_of_failure s.paid nn hj src hy yf ok
    exact ⟨T,k,req.localSub,req.size,req.protectedHeads,req.wants⟩
  obtain ⟨σ,hσ⟩ := Quartet.route s.clear (reach k)
  let Q := swapIn B j T
  have kq : Deck C P Q := (deck s.paid).change hj
    (sub.trans (insert_subset hy (s.paid.active _ hj).2)) size
    ((deck s.paid).local_disjoint yf sub)
  have guards (l : I) : Guarded v B (Q l) := by
    by_cases eq : l = j
    · simpa [eq,Q] using guard
    rw [show Q l = B l from swapIn_off _ eq]
    exact fun i => s.paid.efx i l
  have endgain : value v k (B k) < value v k (Q (σ k)) := by
    simpa [Q,hσ.endslot] using want
  have gain (i : I) : value v i (B i) ≤ value v i (Q (σ i)) := by
    by_cases hi : i = k
    · exact hi.symm ▸ endgain.le
    have off : σ i ≠ j := fun e => hi (σ.injective (e.trans hσ.endslot.symm))
    rw [show Q (σ i) = B (σ i) from swapIn_off T off]
    rcases hσ.loose i hi with he|he
    · rw [he]
    exact le_of_lt he
  apply s.noGain _ (s.comparison Q kq guards σ gain) (fun i _ => gain i)
  refine ⟨j,jd,?_⟩
  by_cases jk : j = k
  · exact jk.symm ▸ endgain
  have moved : σ j ≠ j := fun e => jk (σ.injective (e.trans hσ.endslot.symm))
  rw [show Q (σ j) = B (σ j) from swapIn_off T moved]
  exact (hσ.loose j jk).resolve_left moved

end Debt
#print axioms Debt.single_source_impossible
end EFXNPlusFive.CommonJoint
