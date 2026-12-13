import EFXNPlusFive.CommonOneVacancy
import EFXNPlusFive.CommonReach

/-!
# Two disjoint rematching regions with the actual old bare receipts [1013]

For the prospective transplant, first open the *other* active position,
then open the named position on its complement. Each opening gives a
literal permutation paying old prices except at the released row. The
closed complement is exhausted by the second opening, since a residual
all-bare set could not have an old active predecessor.
-/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A : I → Finset G} {C P H E : Finset G} {rank : I → ℕ}
  {h u g a q r s : G} {p t m i j e k : I} {σ τ : Equiv.Perm I}
  {d e' x y z δ ε : I} {K X Y F : Finset I} {R : I → Prop} {B V : I → Finset G}

/-- Current position d can be given to i, while all other rows
still earn their original prices. Rows outside the set are fixed. -/
def Releases (v : I → G → ℝ) (O A : I → Finset G) (d : I) (X : Finset I) : Prop :=
  ∀ i ∈ X, ∃ ρ : Equiv.Perm I, ρ i = d ∧
    (∀ j, j ≠ i → value v j (O j) ≤ value v j (A (ρ j))) ∧
    (∀ j, j ∉ X → ρ j = j)

structure OpenSide (v : I → G → ℝ) (O A : I → Finset G) (d : I)
    (R : I → Prop) (X : Finset I) : Prop where
  start : d ∈ X
  region : ∀ j ∈ X, R j
  frees : Releases v O A d X
  closed : ∀ j ∈ X, ∀ i, R i → value v j (O j) ≤ value v j (A i) → i ∈ X

omit [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem open_from (h : Rise v O A) (hd : R d) : ∃ X, OpenSide v O A d R X := by
  let E := fun i j : I => i ≠ d ∧ value v j (O j) ≤ value v j (A i)
  obtain ⟨X,s⟩ := CommonReach.create E R d hd
    (fun i ne => ⟨ne,h i⟩) (fun _ f => (f d).1 rfl)
  refine ⟨X,s.start,s.region,?_,?_⟩
  · intro i hi
    obtain ⟨ρ,free,pay,fix⟩ := s.paths i hi
    refine ⟨ρ.symm,ρ.symm_apply_eq.mpr free.symm,?_,?_⟩
    · intro j ne
      have nj : ρ.symm j ≠ d := fun eq => ne ((ρ.symm_apply_eq.mp eq).trans free)
      simpa only [ρ.apply_symm_apply] using (pay _ nj).2
    exact fun j hj => ρ.symm_apply_eq.mpr (fix j hj).symm
  intro j hj i hi price
  by_cases eq : i = d
  · exact eq ▸ s.start
  exact (s.closed j hj i hi ⟨eq,price⟩).1

/-- K contains position δ and not ε; X is the remaining non-T region.
Every affordable purchaser of a bare position in K lies in K. -/
structure Island (v : I → G → ℝ) (O A : I → Finset G) (t δ ε : I)
    (K X : Finset I) : Prop where
  first : δ ∈ K
  second : ε ∈ X
  apart : Disjoint K X
  covers : ∀ i, ¬ Home v O t i ↔ i ∈ K ∨ i ∈ X
  left : Releases v O A δ K
  right : Releases v O A ε X
  shut : ∀ j ∈ K, j ≠ δ → ∀ i, ¬ Home v O t i →
    value v i (O i) ≤ value v i (A j) → i ∈ K

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem Order.flip (ord : Order p m δ ε) : Order p m ε δ :=
  Or.symm ord |>.imp (fun x => And.symm x) (fun x => And.symm x)

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem Order.other (ord : Order p m (σ δ) (σ ε)) (nd : i ≠ δ) (ne : i ≠ ε) :
    σ i ≠ p ∧ σ i ≠ m := by
  have a : σ i ≠ σ δ := fun f => nd (σ.injective f)
  have b : σ i ≠ σ ε := fun f => ne (σ.injective f)
  rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨a,b⟩
  exact ⟨b,a⟩

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem split_island (D : Pose v O p t m P H A σ)
    (ord : Order p m (σ δ) (σ ε)) (out : ¬ Home v O t m) :
    ∃ K X, Island v O A t δ ε K X := by
  classical
  have hp : ¬ Home v O t p := fun tp => (distinct L.paid).1.symm (L.psource.no_entry tp)
  have nd : ¬ Home v O t δ := by
    intro inside
    have old : Home v O t (σ δ) := by rw [D.frozen _ inside];exact inside
    rcases ord with ⟨eq,_⟩|⟨eq,_⟩
    · exact hp (eq ▸ old)
    exact out (eq ▸ old)
  have ne : ¬ Home v O t ε := by
    intro inside
    have old : Home v O t (σ ε) := by rw [D.frozen _ inside];exact inside
    rcases ord with ⟨_,eq⟩|⟨_,eq⟩
    · exact out (eq ▸ old)
    exact hp (eq ▸ old)
  have ed : ε ≠ δ := by
    intro eq
    have same := congrArg σ eq
    rcases ord with ⟨a,b⟩|⟨a,b⟩
    · exact (distinct L.paid).2.1 (a.symm.trans (same.symm.trans b))
    exact (distinct L.paid).2.1 (b.symm.trans (same.trans a))
  obtain ⟨X,f⟩ := open_from (d := ε) (R := fun i => ¬ Home v O t i ∧ i ≠ δ) D.rise ⟨ne,ed⟩
  have dx : δ ∉ X := fun h' => (f.region _ h').2 rfl
  obtain ⟨K,b⟩ := open_from (d := δ) (R := fun i => ¬ Home v O t i ∧ i ∉ X) D.rise ⟨nd,dx⟩
  have apart : Disjoint K X := disjoint_left.mpr (fun j hj => (b.region _ hj).2)
  let F := univ.filter fun j => ¬ Home v O t j ∧ j ∉ K ∧ j ∉ X
  have mem (i : I) : i ∈ F ↔ ¬ Home v O t i ∧ i ∉ K ∧ i ∉ X := by simp [F]
  have old {i : I} (hi : i ∈ F) : A i = O (σ i) := by
    obtain ⟨_,ik,ix⟩ := (mem i).mp hi
    have side := ord.other (i := i) (fun eq => ik (eq ▸ b.start)) (fun eq => ix (eq ▸ f.start))
    exact D.aside side.1 side.2
  have pull {i j : I} (hi : i ∈ F) (o : ¬ Home v O t j)
      (pay : value v j (O j) ≤ value v j (A i)) : j ∈ F := by
    obtain ⟨no,ik,ix⟩ := (mem i).mp hi
    exact (mem j).mpr ⟨o,fun jk => ik (b.closed _ jk i ⟨no,ix⟩ pay),
      fun jx => ix (f.closed _ jx i ⟨no,fun eq => ik (eq ▸ b.start)⟩ pay)⟩
  have full : F.image σ = F := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ σ.injective])
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact pull hj (D.frozen.out ((mem _).mp hj).1) (by rw [old hj])
  have past {i j : I} (path : Walk (Arrow v O) j i) (hi : i ∈ F) : j ∈ F := by
    induction path with
    | refl => exact hi
    | @tail x y pre edge ih =>
      have nx : ¬ Home v O t x := fun tx => ((mem _).mp hi).1 (tx.tail edge)
      obtain ⟨k,hk,eq⟩ := mem_image.mp (show y ∈ F.image σ by rwa [full])
      exact ih (pull hk nx (by rw [old hk,eq];exact le_of_lt edge))
  have empty {i : I} (hi : i ∈ F) : False := by
    have reject (r : I) (hr : r ∈ F) : r ≠ p ∧ r ≠ m := by
      obtain ⟨k,hk,eq'⟩ := mem_image.mp (show r ∈ F.image σ by rwa [full])
      obtain ⟨_,kk,kx⟩ := (mem _).mp hk
      rw [← eq']
      exact ord.other (fun e => kk (e ▸ b.start)) (fun e => kx (e ▸ f.start))
    rcases L.origins i with pi|ti|mi
    · exact (reject _ (past pi hi)).1 rfl
    · exact ((mem _).mp hi).1 ti
    exact (reject _ (past mi hi)).2 rfl
  have covers (i : I) : ¬ Home v O t i ↔ i ∈ K ∨ i ∈ X := by
    refine ⟨fun o => ?_,fun h' => h'.elim (fun hi => (b.region _ hi).1)
      (fun hi => (f.region _ hi).1)⟩
    by_contra h'
    exact empty ((mem _).mpr ⟨o,not_or.mp h'⟩)
  refine ⟨K,X,b.start,f.start,apart,covers,b.frees,f.frees,?_⟩
  intro j hj diff i o pay
  refine ((covers _).mp o).resolve_right ?_
  intro ix
  exact (b.region _ hj).2 (f.closed _ ix j ⟨(b.region _ hj).1,diff⟩ pay)

end TwoLow
#print axioms TwoLow.split_island
end
end EFXNPlusFive.CommonTopMenu
