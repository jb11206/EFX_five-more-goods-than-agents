import EFXNPlusFive.CommonDoor

/-!
# Physical one-island transplant [1013]

We preserve all old position labels, including which bare goods move
where. The additional first-run active packet can replace the second-run
active packet at its actual seat only when it pays at least as much.
Cycle resolution then improves on the resulting receipts, not on an
assumed common lower bound for two incompatible histories.
-/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A : I → Finset G} {C P H E : Finset G} {rank : I → ℕ}
  {h u g a q r s : G} {p t m i j e k : I} {σ τ : Equiv.Perm I}
  {d e' x y z δ ε : I} {K X Y F : Finset I} {R : I → Prop} {B V : I → Finset G}
variable {Q W : Finset G}

omit [Fintype G] [DecidableEq G] in
theorem graft_slots (σ τ : Equiv.Perm I) (K : Finset I)
    (sub : K.image σ ⊆ K.image τ) :
    ∃ η : Equiv.Perm I, (∀ i ∈ K, η i = τ i) ∧ (∀ i ∉ K, η i = σ i) ∧
      (∀ i ∈ K, ∃ j ∈ K, η i = σ j) := by
  have same : K.image σ = K.image τ := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ σ.injective,card_image_of_injective _ τ.injective])
  have in_set (i : I) (hi : i ∈ K) : ∃ j ∈ K, τ i = σ j := by
    obtain ⟨j,hj,e⟩ := mem_image.mp (show τ i ∈ K.image σ by rw [same];exact mem_image_of_mem _ hi)
    exact ⟨j,hj,e.symm⟩
  let f (i : I) := if i ∈ K then τ i else σ i
  have back (i j : I) (hi : i ∈ K) (hj : j ∉ K) (eq : f i = f j) : False := by
    obtain ⟨k,hk,ek⟩ := in_set i hi
    have ss : σ k = σ j := by simpa only [f,ite_eq_left hi,ite_eq_right hj,ek] using eq
    exact hj (σ.injective ss ▸ hk)
  have inj : Function.Injective f := by
    intro i j eq
    by_cases hi : i ∈ K
    · by_cases hj : j ∈ K
      · exact τ.injective (by simpa only [f,ite_eq_left hi,ite_eq_left hj] using eq)
      exact (back _ _ hi hj eq).elim
    by_cases hj : j ∈ K
    · exact (back _ _ hj hi eq.symm).elim
    exact σ.injective (by simpa only [f,ite_eq_right hi,ite_eq_right hj] using eq)
  let η := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have pos (i) (hi : i ∈ K) : η i = τ i := ite_eq_left hi
  refine ⟨η,pos,fun i hi => ite_eq_right hi,?_⟩
  intro i hi
  rw [pos _ hi]
  exact in_set i hi

namespace Island
variable (S : Island v O A t δ ε K X)
include S

omit [Fintype G] [DecidableEq G] in
theorem paste_slots (D : Pose v O p t m P H A σ) (ord : Order p m (σ δ) (σ ε))
    (T : Pose v O p t m Q W B τ) (here : τ.symm p ∈ K) :
    ∃ η : Equiv.Perm I, (∀ i ∉ K, η i = σ i) ∧
      (∀ i ∈ K, (τ i = p ∧ η i = σ δ) ∨ (τ i ≠ p ∧ τ i ≠ m ∧ η i = τ i)) := by
  let κ := Equiv.swap p (σ δ)
  have mark : κ p = σ δ := Equiv.swap_apply_left _ _
  have fix {j : I} (hj : j ∈ K) (nd : j ≠ δ) : κ (σ j) = σ j :=
    Equiv.swap_apply_of_ne_of_ne (S.side ord hj nd).1 (fun eq => nd (σ.injective eq))
  have sub : K.image σ ⊆ K.image (τ.trans κ) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    by_cases jd : j = δ
    · subst j;exact mem_image.mpr ⟨τ.symm p,here,by simp [mark]⟩
    obtain ⟨np,nm⟩ := S.side ord hj jd
    let r := τ.symm (σ j)
    have tr : τ r = σ j := τ.apply_symm_apply _
    have out : ¬ Home v O t r := by
      intro hr
      exact D.frozen.out (S.left_out hj) (by rw [← tr,T.frozen _ hr];exact hr)
    have eq : B r = A j := by
      rw [T.aside (fun h' => np (tr.symm.trans h')) (fun h' => nm (tr.symm.trans h')),
        tr,D.aside np nm]
    have rk := S.shut _ hj jd r out (by rw [← eq];exact T.rise r)
    exact mem_image.mpr ⟨r,rk,by simp [tr,fix hj jd]⟩
  obtain ⟨η,inside,outside,image⟩ := graft_slots _ _ _ sub
  refine ⟨η,outside,?_⟩
  intro i hi
  obtain ⟨j,hj,e⟩ := image i hi
  have eq : κ (τ i) = σ j := (inside _ hi).symm.trans e
  by_cases jd : j = δ
  · subst j;exact Or.inl ⟨κ.injective (eq.trans mark.symm),e⟩
  have tj : τ i = σ j := κ.injective (eq.trans (fix hj jd).symm)
  obtain ⟨np,nm⟩ := S.side ord hj jd
  exact Or.inr ⟨fun h' => np (tj.symm.trans h'),fun h' => nm (tj.symm.trans h'),e.trans tj.symm⟩

omit [Fintype G] [DecidableEq G] in
theorem splice (D : Pose v O p t m P H A σ) (ord : Order p m (σ δ) (σ ε))
    (T : Pose v O p t m Q W B τ) (here : τ.symm p ∈ K)
    (strict : ∀ i, τ i = p → value v i (O i) < value v i Q)
    (cap : ∀ i, value v i Q ≤ value v i (A δ)) :
    ∃ V ρ, Pose v O p t m P H V ρ ∧
      (∀ i ∈ K, value v i (B i) ≤ value v i (V i)) ∧
      (∀ i ∉ K, value v i (A i) ≤ value v i (V i)) := by
  obtain ⟨η,outside,inside⟩ := S.paste_slots D ord T here
  let N := board O p t m P (O t) H ∘ η
  have fix : Fixed v O t η := fun i hi =>
    (outside i (fun ik => S.left_out ik hi)).trans (D.frozen i hi)
  have old (i : I) (hi : i ∉ K) : N i = A i := by
    simp only [N,Function.comp_apply,outside i hi,D.mounts]
  have home : Still v O t N := fun i hi =>
    (old i (fun ik => S.left_out ik hi)).trans (D.home i hi)
  have both (i : I) (hi : i ∈ K) :
      (N i = O i ∨ value v i (O i) < value v i (N i)) ∧ value v i (B i) ≤ value v i (N i) := by
    rcases inside i hi with ⟨ip,id'⟩|⟨np,nm,eq⟩
    · have new : N i = A δ := by simp only [N,Function.comp_apply,id',D.mounts]
      rw [new,T.left ip]
      exact ⟨Or.inr ((strict i ip).trans_le (cap i)),cap i⟩
    have new : N i = B i := by
      rw [T.aside np nm]
      change board O p t m P (O t) H (η i) = O (τ i)
      rw [eq]
      by_cases it : τ i = t
      · simp [board,it,show t ≠ p from fun f => np (it.trans f)]
      simp [board,np,it,nm]
    rw [new]
    exact ⟨T.more i,le_rfl⟩
  have more : Advance v O N := by
    intro i
    by_cases ik : i ∈ K
    · exact (both i ik).1
    rw [old _ ik]
    exact D.more i
  obtain ⟨μ,mv,clr⟩ := settle v O t N
  refine ⟨N ∘ μ,μ.trans η,⟨rfl,mv.1.trans fix,?_,more.trans mv.more,clr⟩,?_,?_⟩
  · intro i hi
    simpa only [Function.comp_apply,mv.1 _ hi] using home i hi
  · exact fun i hi => (both i hi).2.trans (mv.rise i)
  intro i hi
  rw [← old i hi]
  exact mv.rise i

end Island
#print axioms Island.splice
end
end EFXNPlusFive.CommonTopMenu
