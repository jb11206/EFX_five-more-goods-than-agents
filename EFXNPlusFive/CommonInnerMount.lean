import EFXNPlusFive.CommonInnerBareDeck

/-! The physical original outside stock, through an actual Pose and
bare-source Slide. The current new ticket and retained ticket come from
real distinct slots. Every unmarked outside seat carries a genuine old
label other than z. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A W : I → Finset G} {C P Q M : Finset G}
  {p t m s : I} {σ : Equiv.Perm I} {z : G}

omit [Fintype G] in
theorem outerStock_inventory (old : PaidThree v C {p,t,m} O) :
    SideInventory (fun i => ¬ Home v O t i) O (outerStock v O t) := by
  refine ⟨fun x => outerStock_exact _,fun i j _ _ x => old.unique i j x⟩

omit [Fintype G] in
theorem outerStock_after_p (old : PaidThree v C {p,t,m} O)
    (pout : ¬ Home v O t p) (hm : Home v O t m) :
    outerStock v O t \ O p = outerStock v O t \ C := by
  ext x
  constructor
  · intro hx
    obtain ⟨stock,np⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨stock,?_⟩
    intro xc
    obtain ⟨i,out,mem⟩ := (outerStock_exact x).mp stock
    have active := ((CommonJoint.deck old).where_active i mem).mp xc
    simp only [mem_insert,mem_singleton] at active
    rcases active with rfl|rfl|rfl
    · exact np mem
    · exact out .refl
    exact out hm
  intro hx
  obtain ⟨stock,off⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨stock,fun yes => off ((old.active p (by simp)).2 yes)⟩

omit [Fintype G] in
theorem Pose.outer_inventory (D : Pose v O p t m P M A σ)
    (old : PaidThree v C {p,t,m} O) (pout : ¬ Home v O t p)
    (hm : Home v O t m) (pc : P ⊆ C) :
    SideInventory (fun i => ¬ Home v O t i) A ((outerStock v O t \ C) ∪ P) := by
  have before := outerStock_inventory old
  have trim := outerStock_after_p old pout hm
  have sep : Disjoint P (outerStock v O t \ O p) := by
    rw [trim]
    exact disjoint_left.mpr (fun _ x y => (mem_sdiff.mp y).2 (pc x))
  have replaced := before.replace pout sep
  have moved := replaced.outer_permute σ D.frozen
  rw [trim] at moved
  have eq (i : I) (hi : ¬ Home v O t i) : A i = (swapIn O p P ∘ σ) i := by
    rw [D.mounts]
    have tm : σ i ≠ t := fun eq => D.frozen.out hi (eq.symm ▸ (.refl : Home v O t t))
    have mm : σ i ≠ m := fun eq => D.frozen.out hi (eq.symm ▸ hm)
    simp [Function.comp_apply,board,swapIn,tm,mm]
  refine ⟨?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i,hi,hx'⟩ := (moved.image x).mp hx
      exact ⟨i,hi,by rwa [eq i hi]⟩
    rintro ⟨i,hi,hx⟩
    exact (moved.image x).mpr ⟨i,hi,by rwa [← eq i hi]⟩
  intro i j hi hj x hx hy
  exact moved.unique i j hi hj x (by rwa [← eq i hi]) (by rwa [← eq j hj])

#print axioms Pose.outer_inventory
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A W : I → Finset G} {C P Q M : Finset G}
  {p t m s : I} {σ : Equiv.Perm I} {z : G}

omit [Fintype G] in
/-- Inventory of the actual bare release, with ownership tracked
through both permutations. The released label is not a third ticket. -/
theorem Pose.mount_bare (D : Pose v O p t m P M A σ)
    (old : PaidThree v C {p,t,m} O) (pout : ¬ Home v O t p)
    (hm : Home v O t m) (pc : P ⊆ C) (qc : Q ⊆ C)
    (pq : Disjoint P Q) (zc : z ∉ C) (zs : A s = {z}) (step : Slide v O t A W s Q) :
    ∃ d u, ¬ Home v O t d ∧ ¬ Home v O t u ∧ d ≠ u ∧
      W u = P ∧ W d = Q ∧ W ≠ A ∧
      z ∈ outerStock v O t ∧
      SideInventory (fun i => ¬ Home v O t i) W
        (((outerStock v O t \ C).erase z) ∪ P ∪ Q) ∧
      (∀ i, ¬ Home v O t i → i ≠ d → i ≠ u →
        ∃ x, x ∉ C ∧ x ≠ z ∧ W i = {x}) := by
  classical
  have init := D.outer_inventory old pout hm pc
  have zsIn : z ∈ A s := by simp [zs]
  let E := outerStock v O t \ C
  have zOld : z ∈ outerStock v O t := by
    have yes := (init.image z).mpr ⟨s,step.source,zsIn⟩
    rcases mem_union.mp yes with out|pc'
    · exact (mem_sdiff.mp out).1
    exact (zc (pc pc')).elim
  have eq : (E ∪ P) \ A s = E.erase z ∪ P := by
    rw [zs]
    ext x; simp only [mem_sdiff,mem_union,mem_erase,mem_singleton]
    constructor
    · rintro ⟨xE|xP,ne⟩
      · exact Or.inl ⟨ne,xE⟩
      exact Or.inr xP
    rintro (⟨ne,xe⟩|xp)
    · exact ⟨Or.inl xe,ne⟩
    exact ⟨Or.inr xp,fun xe => zc (pc (xe ▸ xp))⟩
  have fresh : Disjoint Q ((E ∪ P) \ A s) := by
    rw [eq]
    exact disjoint_left.mpr (fun x xq e =>
      (mem_union.mp e).elim (fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 (qc xq))
        (fun h => disjoint_left.mp pq h xq))
  have stock := init.replace step.source fresh
  change SideInventory (fun i => ¬ Home v O t i) (swapIn A s Q)
    ((E ∪ P) \ A s ∪ Q) at stock
  rw [eq] at stock
  obtain ⟨ρ,fix,changeW⟩ := step.route
  have eqf : Function.update A s Q = swapIn A s Q := by
    funext i
    by_cases hi : i = s
    · rw [hi,Function.update_self,swapIn_self]
    rw [Function.update_of_ne hi,swapIn_off _ hi]
  rw [eqf] at changeW
  have inventory : SideInventory (fun i => ¬ Home v O t i) W (E.erase z ∪ P ∪ Q) :=
    changeW.symm ▸ stock.outer_permute ρ fix
  let d := ρ.symm s
  let u := ρ.symm (σ.symm p)
  have symm_out (τ : Equiv.Perm I) (f : Fixed v O t τ) {i : I}
      (away : ¬ Home v O t i) : ¬ Home v O t (τ.symm i) := by
    intro hi
    have h' : Home v O t (τ (τ.symm i)) := (f _ hi).symm ▸ hi
    exact away (by simpa using h')
  have dOut := symm_out ρ fix step.source
  have origU := symm_out σ D.frozen pout
  have uOut := symm_out ρ fix origU
  have sp : s ≠ σ.symm p := by
    intro e
    have seq : σ s = p := σ.eq_symm_apply.mp e
    have oldP := D.left seq
    have inC : z ∈ C := pc (oldP ▸ zsIn)
    exact zc inC
  have dNeU : d ≠ u := fun e => sp (ρ.symm.injective e)
  have atD : W d = Q := by
    rw [changeW]
    simp [d]
  have atU : W u = P := by
    rw [changeW]
    change swapIn A s Q (ρ (ρ.symm (σ.symm p))) = P
    rw [Equiv.apply_symm_apply,swapIn_off _ sp.symm]
    exact D.left (σ.apply_symm_apply p)
  have nonidentical : W ≠ A := by
    intro eq
    obtain ⟨i,lt⟩ := step.improved
    rw [eq] at lt
    exact lt_irrefl _ lt
  refine ⟨d,u,dOut,uOut,dNeU,atU,atD,nonidentical,zOld,inventory,?_⟩
  intro i hi id' iu
  have rio : ¬ Home v O t (ρ i) := fix.out hi
  have ns : ρ i ≠ s := fun e => id' (ρ.eq_symm_apply.mpr e)
  have np : σ (ρ i) ≠ p := fun e => iu (ρ.eq_symm_apply.mpr (σ.eq_symm_apply.mpr e))
  have nm : σ (ρ i) ≠ m := fun e => D.frozen.out rio (e.symm ▸ hm)
  obtain ⟨x,xc,oldbare⟩ := D.aside_mem old rio np nm
  have xz : x ≠ z := by
    intro eq
    have dup : z ∈ A (ρ i) := by simp [oldbare,eq]
    exact ns (init.unique _ _ rio step.source z dup zsIn)
  exact ⟨x,xc,xz,by
    rw [changeW,Function.comp_apply,swapIn_off _ ns,oldbare]⟩

#print axioms Pose.mount_bare
end EFXNPlusFive.CommonTopMenu
