import EFXNPlusFive.CommonInnerHighBills
import EFXNPlusFive.CommonOutsideStart

/-! The selected exterior price market has a single genuine private
first label. The original p row cannot itself buy a g+T-arm pair;
this uses the t-side crossed arm, not whether m is inside or outside t. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G} {p t m i : I}
  {rank : I → ℕ} {h u g x z : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem no_p_g (hx : x ∈ O t) : value v p {x,g} ≤ value v p (O p) := by
  obtain ⟨_,_,a,ha,j,path,_,_,want,_⟩ := s.layout.low_sources
  obtain ⟨b,hb⟩ := card_eq_one.mp (show ((O p).erase a).card = 1 by
    rw [card_erase_of_mem ha,s.pair])
  have arms : O p = {a,b} := by rw [← hb,insert_erase ha]
  have ab : a ≠ b := fun e => notMem_erase a (O p) (by rw [hb]; exact mem_singleton.mpr e)
  have bp : b ∈ O p := by rw [arms]; simp
  have gx : g ≠ x := fun eq => s.spare.free t (eq.symm ▸ hx)
  have bx : b ≠ x := fun eq =>
    (distinct s.paid).1 (s.paid.unique p t x (eq ▸ bp) hx)
  have pout : ¬ Home v O t p := fun path => (distinct s.paid).1 (s.psource.no_entry path).symm
  have low : value v p {b,x} ≤ value v p (O p) := by
    apply le_of_not_gt
    intro bid
    exact s.trial.no_crossed_arms (by simp) (by simp) (distinct s.paid).1
      bp ha ab.symm hx s.spare.mem (.inr s.spare.free) gx.symm .refl path pout bid want.le
  rw [pair_comm x g]
  exact (CommonOutside.swap_price gx bx (s.spare_at_pair (by simp) s.pair bp)).trans low

theorem chosen_mixed (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (guard : HomeMixed v O p t u) (addHigh : Prop) :
    ∃ P σ, Chosen v O p (fun i => ¬ Home v O t i)
      (fun T => (∃ c ∈ O p, T = {c,u}) ∨ addHigh ∧ T = {h,g}) P σ := by
  obtain ⟨j,c,cp,out,path,buy,_⟩ := s.mixed_exterior hx bid guard
  apply choose_mount
  let legal := fun T : Finset G => (∃ c ∈ O p, T = {c,u}) ∨ addHigh ∧ T = {h,g}
  have inside : legal {c,u} := Or.inl ⟨c,cp,rfl⟩
  obtain ⟨σ,mount⟩ := mount_of_path (X:=fun k => ¬ Home v O t k) s.trial.clear inside path
    (fun k prev hi => out (hi.trans prev)) buy
  exact ⟨{c,u},σ,mount⟩

end TwoLow

variable {P : Finset G} {σ : Equiv.Perm I} {D : Finset G → Prop}
theorem chosen_to_pose (s : TwoLow v C rank O p t m h u g)
    (chosen : Chosen v O p (fun i => ¬ Home v O t i) D P σ) :
    Pose v O p t m P (O m) (seated O p P σ) σ := by
  have board_eq (i : I) : seated O p P σ i = board O p t m P (O t) (O m) (σ i) := by
    simp only [seated,swapIn,board]
    split_ifs with ip it im <;> simp_all only
  refine ⟨funext board_eq,fun i hi => chosen.fixed i (not_not_intro hi),?_,?_,chosen.clear⟩
  · intro i hi
    have fix := chosen.fixed i (not_not_intro hi)
    have pout : i ≠ p := fun eq => (distinct s.paid).1 (s.psource.no_entry (eq ▸ hi)).symm
    simp [seated,swapIn,fix,pout]
  intro i
  rcases chosen.change i with ⟨fix,out⟩|strict
  · exact Or.inl (by simp [seated,swapIn,fix,out])
  exact Or.inr strict

#print axioms TwoLow.no_p_g
#print axioms TwoLow.chosen_mixed
#print axioms chosen_to_pose
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C P : Finset G} {p t m : I}
  {rank : I → ℕ} {h u g : G} {σ : Equiv.Perm I} {D : Finset G → Prop}

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem Pose.seated_eq (pose : Pose v O p t m P (O m) A σ) :
    A = fun i => seated O p P σ i := by
  rw [pose.mounts]
  funext i
  simp only [Function.comp_apply,seated,swapIn,board]
  split_ifs with ip it im <;> simp_all only

omit [Fintype I] [Fintype G] in
theorem Pose.to_mount (pose : Pose v O p t m P (O m) A σ)
    (old : PaidThree v C {p,t,m} O) (distinctP : ∀ i, P ≠ O i) (ok : D P) :
    Mount v O p (fun i => ¬ Home v O t i) D P σ := by
  refine ⟨ok,?_,?_⟩
  · intro i yes
    classical
    exact pose.frozen i (not_not.mp yes)
  intro i
  have local_eq : A i = seated O p P σ i := congrFun pose.seated_eq i
  rcases pose.more i with eq|strict
  · have np : σ i ≠ p := fun e => distinctP i ((pose.left e).symm.trans eq)
    have same : O (σ i) = O i := ((seated_off (T:=P) np).symm.trans local_eq.symm).trans eq
    obtain ⟨z,hz⟩ := (CommonJoint.deck old).assigned (σ i)
    have id : σ i = i := old.unique _ _ z hz (same ▸ hz)
    exact Or.inl ⟨id,fun e => np (id.trans e)⟩
  exact Or.inr (by rwa [← local_eq])

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem market_ticket_new (legal : (∃ c ∈ O p, P = {c,u}) ∨ P = {h,g}) :
    ∀ i, P ≠ O i := by
  intro i eq
  rcases legal with ⟨c,cp,rfl⟩|rfl
  · have cu : c ∈ O i := eq ▸ (show c ∈ ({c,u} : Finset G) by simp)
    have uu : u ∈ O i := eq ▸ (show u ∈ ({c,u} : Finset G) by simp)
    have ip : i = p := s.paid.unique _ _ c cu cp
    have im : i = m := s.paid.unique _ _ u uu (by rw [s.topPair]; simp)
    exact (distinct s.paid).2.1 (ip.symm.trans im)
  exact s.spare.free i (eq ▸ (show g ∈ ({h,g} : Finset G) by simp))

end TwoLow

#print axioms Pose.to_mount
#print axioms TwoLow.market_ticket_new
end EFXNPlusFive.CommonTopMenu
