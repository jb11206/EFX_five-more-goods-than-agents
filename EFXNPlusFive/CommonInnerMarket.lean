import EFXNPlusFive.CommonInnerMixed
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm

/-! Initial physical market on the left of the old t cone. The
old right receipts are merely the reference prices, not claims
that u is simultaneously allocated in a mixed left ticket and M. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A W : I → Finset G} {C P Q : Finset G}
  {p t m i j : I} {rank : I → ℕ} {h u g x c : G}

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem exterior_own_path (route : Home v O p j) (out : ¬ Home v O t j) :
    Walk (Away v O t O) p j := by
  induction route with
  | refl => exact .refl
  | @tail r j prev edge ih =>
    have rOut : ¬ Home v O t r := fun ready => out (ready.tail edge)
    exact (ih rOut).tail ⟨rOut,out,edge⟩

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem mixed_market_start (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (guard : HomeMixed v O p t u) :
    ∃ c ∈ O p, ∃ A σ, Pose v O p t m {c,u} (O m) A σ := by
  obtain ⟨j,c,pc,out,path,price,_⟩ := s.mixed_exterior hx bid guard
  have setup := s.original
  obtain ⟨A,slide⟩ := give setup.clear (exterior_own_path path out) out price
  obtain ⟨σ,pose⟩ := setup.shift_left (s:=p) rfl slide
  exact ⟨c,pc,A,σ,pose⟩

/-- Fixed original p/t labels give a finite market. The all-in case
adds h+g to the mixed tickets; a binding centre-price comparison
can exclude it in the other case. -/
theorem select_mixed_market (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (guard : HomeMixed v O p t u) (addHigh : Prop) :
    ∃ P A σ, Pose v O p t m P (O m) A σ ∧
      ((∃ c ∈ O p, P = {c,u}) ∨ addHigh ∧ P = {h,g}) ∧
      ∀ Q W τ, Pose v O p t m Q (O m) W τ →
        ((∃ c ∈ O p, Q = {c,u}) ∨ addHigh ∧ Q = {h,g}) →
        ¬ (Rise v A W ∧ ∃ j, value v j (A j) < value v j (W j)) := by
  obtain ⟨c,cp,A,σ,pose⟩ := s.mixed_market_start hx bid guard
  exact choose_inner (fun P _ => (∃ c ∈ O p, P = {c,u}) ∨ addHigh ∧ P = {h,g})
    ⟨{c,u},A,σ,pose,Or.inl ⟨c,cp,rfl⟩⟩

end TwoLow

noncomputable def lastRank (p i : I) : ℕ := by
  classical
  exact if i = p then Fintype.card I else (Fintype.equivFin I i).val

omit [DecidableEq G] [Fintype G] in
theorem lastRank_injective (p : I) : Function.Injective (lastRank p) := by
  intro i j eq
  by_cases ip : i = p <;> by_cases jp : j = p
  · exact ip.trans jp.symm
  · have bound := (Fintype.equivFin I j).isLt
    simp [lastRank,ip,jp] at eq
    omega
  · have bound := (Fintype.equivFin I i).isLt
    simp [lastRank,ip,jp] at eq
    omega
  apply (Fintype.equivFin I).injective
  apply Fin.ext
  simpa [lastRank,ip,jp] using eq

omit [DecidableEq G] [Fintype G] in
theorem lastRank_last {p i : I} (ne : i ≠ p) : lastRank p i < lastRank p p := by
  simp [lastRank,ne]

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem lex_mixed_market (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (guard : HomeMixed v O p t u) (addHigh : Prop) :
    ∃ P A σ, Pose v O p t m P (O m) A σ ∧
      ((∃ c ∈ O p, P = {c,u}) ∨ addHigh ∧ P = {h,g}) ∧
      ∀ Q W τ, Pose v O p t m Q (O m) W τ →
        ((∃ c ∈ O p, Q = {c,u}) ∨ addHigh ∧ Q = {h,g}) →
        ∀ j, value v j (A j) < value v j (W j) →
          ∃ l, lastRank p l < lastRank p j ∧ value v l (W l) < value v l (A l) := by
  classical
  let B : Finset G × Equiv.Perm I → I → Finset G :=
    fun q => board O p t m q.1 (O t) (O m) ∘ q.2
  let legal (q : Finset G × Equiv.Perm I) : Prop :=
    Pose v O p t m q.1 (O m) (B q) q.2 ∧
      ((∃ c ∈ O p, q.1 = {c,u}) ∨ addHigh ∧ q.1 = {h,g})
  obtain ⟨c,cp,A,σ,pose⟩ := s.mixed_market_start hx bid guard
  have same : A = B ({c,u},σ) := pose.mounts
  have existsLegal : ∃ q, legal q := by
    refine ⟨({c,u},σ),?_,Or.inl ⟨c,cp,rfl⟩⟩
    rw [← same]; exact pose
  obtain ⟨q,ok,opt⟩ := Early.exists_priorityMax (lastRank p) (lastRank_injective p)
    (fun q i => value v i (B q i)) legal existsLegal
  refine ⟨q.1,B q,q.2,ok.1,ok.2,?_⟩
  intro Q W τ pw allowed j more
  have same : W = B (Q,τ) := pw.mounts
  have inside : legal (Q,τ) := by
    refine ⟨?_,allowed⟩
    rw [← same]; exact pw
  rw [same] at more ⊢
  exact opt (Q,τ) inside j more

end TwoLow
omit [Fintype G] [DecidableEq G] in
/-- At a fixed local maximum, any still-unpaid admissible outside
request must be supplied by a genuine original bare label. This
separates the local optimisation from the physical two-root bill. -/
theorem Pose.bare_market_offer {σ : Equiv.Perm I} (pose : Pose v O p t m P (O m) A σ)
    (old : PaidThree v C {p,t,m} O) (hm : Home v O t m)
    (legal : Finset G → (I → Finset G) → Prop)
    (best : ∀ Q W τ, Pose v O p t m Q (O m) W τ → legal Q W →
      ¬ (Rise v A W ∧ ∃ j, value v j (A j) < value v j (W j)))
    (admit : ∀ W, legal Q W)
    (claim : ∃ j, ¬ Home v O t j ∧ value v j (A j) < value v j Q) :
    ∃ s0 W z, OuterSource v O t A s0 ∧ Slide v O t A W s0 Q ∧ z ∉ C ∧
      A s0 = {z} ∧ Whole v A {z} := by
  obtain ⟨j,out,buy⟩ := claim
  obtain ⟨s0,src,path⟩ := pose.clear.source out
  obtain ⟨W,act⟩ := give pose.clear path out buy
  have lp : σ s0 ≠ p := fun eq => pose.at_inner_max legal best eq act (admit W)
  have lm : σ s0 ≠ m := fun eq => pose.frozen.out src.1 (eq.symm ▸ hm)
  obtain ⟨z,zc,eq⟩ := pose.aside_mem old src.1 lp lm
  exact ⟨s0,W,z,src,act,zc,eq,by rw [← eq]; exact pose.aside_whole src lp lm⟩

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

/-- Finish the h+g market case once both mixed heads are paid on the
left. The right m slot stops holding its reference M and takes the
literal three-label E; apart from this slot no receipt changes. -/
theorem high_winner_finish {σ : Equiv.Perm I}
    (pose : Pose v O p t m {h,g} (O m) A σ)
    (hm : Home v O t m) (guard : HomeMixed v O p t u)
    (left : ∀ i, ¬ Home v O t i → ∀ c ∈ O p, value v i {c,u} ≤ value v i (A i))
    (low : value v m (O t) ≤ v m h) (big : v m h ≤ value v m (insert u (O p))) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  have parts := s.pad_parts.reverse
  have hHeads (i : I) : Heads v i {h,g} (value v i (O i)) :=
    pair_guard (insert_subset s.highest.label (singleton_subset_iff.mpr s.spare.mem))
      (card_pair s.hg) s.paid.paid i
  have tHeads (i : I) : Heads v i (O t) (value v i (O i)) := s.paid.efx i t
  have eHeads (i : I) : Heads v i (insert u (O p)) (value v i (A i)) := by
    apply pad_heads s.trial.nn s.pair ((s.psource i).trans (pose.rise i))
    intro c cp
    by_cases hi : Home v O t i
    · rw [pose.home i hi]
      exact guard i hi c cp
    exact left i hi c cp
  apply board_finish s.trial.nn s.paid parts σ
  intro i
  by_cases im : i = m
  · subst i
    obtain ⟨_,pm,tm⟩ := distinct s.paid
    simp only [pose.frozen m hm,board,ite_eq_right pm.symm,ite_eq_right tm.symm]
    have atoms : Heads v m {h,g} (v m h) :=
      Exterior.pair_head v (fun i => v i h) {h,g} (card_pair s.hg) m
        (fun x hx => s.highest.best m x ((insert_subset s.highest.label
          (singleton_subset_iff.mpr s.spare.mem)) hx))
    exact ⟨Heads.raise atoms big,heads_of_ge s.trial.nn (low.trans big),self_heads s.trial.nn _ _⟩
  have off : σ i ≠ m := fun eq => im (σ.injective (eq.trans (pose.frozen m hm).symm))
  have eq : board O p t m {h,g} (O t) (insert u (O p)) (σ i) = A i := by
    rw [pose.mounts]
    simp [Function.comp_apply,board,off]
  rw [eq]
  exact ⟨Heads.raise (hHeads i) (pose.rise i), Heads.raise (tHeads i) (pose.rise i), eHeads i⟩

end TwoLow
#print axioms TwoLow.mixed_market_start
#print axioms TwoLow.select_mixed_market
#print axioms TwoLow.lex_mixed_market
#print axioms Pose.bare_market_offer
#print axioms TwoLow.high_winner_finish
end EFXNPlusFive.CommonTopMenu
