import EFXNPlusFive.CommonRivalHeads

/-! In a physical rack replace its unique distinguished slot by a
different distinguished ticket, paying the new heads at actual prices. -/
namespace EFXNPlusFive.CommonTopRepair
open Finset
variable {I G : Type*} [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {L : I → ℝ} {D F : Finset G}
  {p m : I} {B : I → Finset G}
theorem Rack.reticket {J : Finset G} (R : Rack v L D p m F B) {r : I} (hr : Other p m r)
    (σ : Equiv.Perm I) (fp : σ p = p) (fm : σ m = m)
    (Y F' : Finset G)
    (part : ∀ x, (x ∈ F ∨ x ∈ B r) ↔ (x ∈ F' ∨ x ∈ Y))
    (disj : ∀ x ∈ Y, x ∉ F') (shape : Regular v L J Y)
    (retains : ∀ i, Other p m i → i ≠ r → Regular v L J (B i))
    (guard : ∀ i, Other p m i → Heads v i J (value v i (switched B σ r Y i)))
    (gain : ∀ i, Other p m i → value v i (B i) ≤ value v i (switched B σ r Y i)) :
    Rack v L J p m F' (switched B σ r Y) := by
  classical
  have move (i : I) (hi : Other p m i) : Other p m (σ i) :=
    ⟨fun e => hi.1 (σ.injective (e.trans fp.symm)),
      fun e => hi.2 (σ.injective (e.trans fm.symm))⟩
  have back (i : I) (hi : Other p m i) : Other p m (σ.symm i) := by
    constructor
    · intro he
      exact hi.1 ((σ.apply_symm_apply i).symm.trans ((congrArg σ he).trans fp))
    · intro he
      exact hi.2 ((σ.apply_symm_apply i).symm.trans ((congrArg σ he).trans fm))
  have out (j : I) (hj : Other p m j) (ne : j ≠ r) (x : G) (hx : x ∈ B j) :
      x ∉ F' ∧ x ∉ Y := by
    have h : ¬ (x ∈ F' ∨ x ∈ Y) := by
      intro h
      rcases (part x).mpr h with hf | hs
      · exact R.free j hj x hx hf
      · exact ne (R.uniq j r hj hr x hx hs)
    exact ⟨fun hg => h (Or.inl hg), fun hg => h (Or.inr hg)⟩
  refine ⟨R.sep, ?_, ?_, ?_, ?_, fun i hi => ⟨(R.paid i hi).1.trans (gain i hi),guard i hi⟩⟩
  · intro g hg
    by_cases hy : g ∈ Y
    · refine ⟨σ.symm r, back r hr, ?_⟩
      simpa [switched] using hy
    have h : ¬ (g ∈ F ∨ g ∈ B r) :=
      fun h => hy (((part g).mp h).resolve_left hg)
    obtain ⟨j,hj,hx⟩ := R.cover g (fun u => h (Or.inl u))
    have ne : j ≠ r := fun e => h (Or.inr (e ▸ hx))
    exact ⟨σ.symm j, back j hj, by simpa [switched, ne] using hx⟩
  · intro i hi x hx
    by_cases hit : σ i = r
    · exact disj x (by simpa [switched,hit] using hx)
    exact (out _ (move i hi) hit x (by simpa [switched,hit] using hx)).1
  · intro i j hi hj x hx hy
    apply σ.injective
    by_cases hit : σ i = r
    · by_cases hit' : σ j = r
      · exact hit.trans hit'.symm
      · exact ((out _ (move j hj) hit' x (by simpa [switched,hit'] using hy)).2
          (by simpa [switched,hit] using hx)).elim
    · by_cases hit' : σ j = r
      · exact ((out _ (move i hi) hit x (by simpa [switched,hit] using hx)).2
          (by simpa [switched,hit'] using hy)).elim
      exact R.uniq _ _ (move i hi) (move j hj) x
        (by simpa [switched,hit] using hx) (by simpa [switched,hit'] using hy)
  · intro i hi
    by_cases hit : σ i = r
    · simpa [switched,hit] using shape
    · simpa [switched,hit] using retains _ (move i hi) hit


#print axioms Rack.reticket
end EFXNPlusFive.CommonTopRepair
