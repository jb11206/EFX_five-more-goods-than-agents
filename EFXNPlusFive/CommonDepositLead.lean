import EFXNPlusFive.CommonDepositPurse

/-! [1236] An actual internal suffix to an A claimant, and the earliest internal predecessor supplying a private start. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

variable {ρ : Equiv.Perm I} {l : I} {f n : G} {M K T : Finset G}

namespace Starting
variable (D : TwoLow v C rank O p t m h u g)
include D

theorem y_clear : Clear (YArrow v O t m) := by
  intro X hn
  obtain ⟨i,hi,src⟩ := D.trial.clear X hn
  exact ⟨i,hi,fun j hj e => src j hj e.2.2⟩

theorem shift (_hm : Home v O t m) (U : Starting v O t m a u d f) :
    ∃ τ : Equiv.Perm I, τ p = p ∧ τ t = t ∧ τ m = m ∧
      (∀ i, ¬ InsideY v O t m i → τ i = i) ∧
      ∀ i, value v i (O i) ≤ value v i (swapIn O d {a,u} (τ i)) := by
  obtain ⟨hd,l,_,path,bid⟩ := U.path
  obtain ⟨τ,rt⟩ := route (y_clear D) path
  have keep (i : I) (out : ¬ InsideY v O t m i) : τ i = i := by
    by_contra ne
    have pref := (rt.along i ne).1
    cases pref with
    | refl => exact out hd
    | tail _ e => exact out e.2.1
  have pt := (distinct D.paid).1
  refine ⟨τ,keep p (fun y => pt.symm (D.psource.no_entry y.1)),keep t (fun y => y.2.1 rfl),
    keep m (fun y => y.2.2 rfl),keep,?_⟩
  intro i
  by_cases il : i = l
  · rw [il,rt.endslot,swapIn_self];exact bid.le
  have off : τ i ≠ d := fun eq => il (τ.injective (eq.trans rt.endslot.symm))
  rw [swapIn_off _ off]
  rcases rt.loose i il with eq|e
  · rw [eq]
  exact le_of_lt e.2.2

theorem of_claim (ap : a ∈ O p) (ih : InsideY v O t m i)
    (bid : value v i (O i) < value v i {a,u}) :
    ∃ d f, Starting v O t m a u d f := by
  obtain ⟨d,src,path⟩ := source_path (y_clear D) i
  have hd : InsideY v O t m d := OnSide.backward
    (show Walk (OnSide (InsideY v O t m) (Arrow v O)) d i from path) ih
  have no : ¬ Home v O m d := by
    have pth : Home v O d i := by
      clear src hd ih bid
      induction path with
      | refl => exact .refl
      | tail _ e ih => exact ih.tail e.2.2
    exact fun md => (D.mixed_buyer ap bid).2.1 (md.trans pth)
  have off : ∀ k, Home v O t k → k ≠ t → value v k (O d) ≤ value v k (O k) := by
    intro k tk kt
    have nd : k = m → ¬ Arrow v O k d := fun eq e => no (by rw [eq] at e;exact .tail .refl e)
    exact le_of_not_gt fun e => src k ⟨⟨tk,kt,fun eq => nd eq e⟩,hd,e⟩
  have first : value v t (O t) < value v t (O d) := by
    have td := hd.1
    cases td with
    | refl => exact (hd.2.1 rfl).elim
    | @tail j _ tj jd =>
      by_cases jt : j = t
      · subst j;exact jd
      exact ((off j tj jt).not_gt jd).elim
  have dp : d ≠ p := fun eq =>
    (distinct D.paid).1.symm (D.psource.no_entry (eq ▸ hd.1))
  obtain ⟨f,_,old⟩ := D.paid.bare d (by simp [dp,hd.2.1,hd.2.2])
  refine ⟨d,f,⟨hd,i,ih,path,bid⟩,old,?_,?_⟩
  · simpa only [old,value,sum_singleton] using first
  intro k tk kt
  simpa only [old,value,sum_singleton] using off k tk kt

end Starting
#print axioms Starting.shift
#print axioms Starting.of_claim
end
end EFXNPlusFive.CommonTopMenu
