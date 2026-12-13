import EFXNPlusFive.CommonTopPose

/-! Physical inventory and payments when a bare source replaces its
singleton by a candidate and the final pool becomes singleton-plus-pad.
Work with the original singleton *label*, even after arbitrary local
permutations, and count every good before matching. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {s d : I} {Q : Finset G} {q : G}

/-- A terminal with at most three distinguished core slots. Every
other slot except the pool remains an actual bare singleton. -/
structure Trident (C : Finset G) (A : I → Finset G) (t d e r : I)
    (P H Q : Finset G) : Prop where
  left : A d = P
  middle : A e = H
  right : A r = Q
  core : ∀ i, A i ⊆ C → i = d ∨ i = e ∨ i = r
  other : ∀ i, i ≠ t → i ≠ d → i ≠ e → i ≠ r → ∃ q, q ∉ C ∧ A i = {q}

omit [Fintype I] [Fintype G] [DecidableEq G] [DecidableEq I] in
theorem Trident.swap (D : Trident C A t d e r P H Q) : Trident C A t d r e P Q H :=
  ⟨D.left,D.right,D.middle,fun i hi => (D.core i hi).imp id Or.symm,
    fun i it id ir ie => D.other i it id ie ir⟩

omit [Fintype I] [Fintype G] [DecidableEq G] [DecidableEq I] in
theorem Trident.turn (D : Trident C A t d e r P H Q) : Trident C A t r d e Q P H := by
  refine ⟨D.right,D.left,D.middle,?_,fun i it ir id ie => D.other i it id ie ir⟩
  intro i hi
  have h' := D.core i hi
  rw [← or_assoc,or_comm] at h'
  exact h'

omit [Fintype G] [DecidableEq I] in
theorem counted (cov : ∀ x, ∃ i, x ∈ A i)
    (uniq : ∀ i j x, x ∈ A i → x ∈ A j → i = j) (y : G) : count A y = 1 := by
  classical
  obtain ⟨j,hj⟩ := cov y
  unfold count
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · exact ite_eq_left hj
  intro i _ ne
  exact ite_eq_right (fun hi => ne (uniq i j y hi hj))

omit [Fintype G] [DecidableEq I] in
theorem found (all : ∀ y, count A y = 1) (y : G) : ∃ i, y ∈ A i := by
  by_contra h'
  push Not at h'
  have e : count A y = 0 := sum_eq_zero fun i _ => ite_eq_right (h' i)
  exact zero_ne_one (e.symm.trans (all y))

omit [Fintype G] in
/-- No assumption that a paying label must have a positive value. -/
theorem release_count (full : ∀ y, count (Function.update A t (insert x Q)) y = 1)
    (old : A s = {q}) (st : s ≠ t) (qx : q ≠ x) (fresh : x ∉ Q)
    (move : B = Function.update A s Q ∘ τ) (ft : τ t = t) (y : G) :
    count (Function.update B t {q,x}) y = 1 := by
  have bt : B t = A t := by simp [move,ft,st.symm]
  have h1 := count_up A t (insert x Q) y
  rw [full,mark_insert fresh] at h1
  have h2 := count_up A s Q y
  rw [old,mark_one] at h2
  have h3 := count_up B t {q,x} y
  rw [bt,show count B y = count (Function.update A s Q) y by rw [move,count_perm],
    mark_two qx] at h3
  omega

namespace Pose
variable (D : Pose v O p t m P H A σ)
include D

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem trident (U : PaidThree v C {p,t,m} O) (Q : Finset G) :
    Trident C (Function.update A t Q) t (σ.symm p) t (σ.symm m) P Q H := by
  have np : σ.symm p ≠ t := fun e => (distinct U).1
    ((σ.apply_symm_apply p).symm.trans ((congrArg σ e).trans D.frozen.hole))
  have nm : σ.symm m ≠ t := fun e => (distinct U).2.2.symm
    ((σ.apply_symm_apply m).symm.trans ((congrArg σ e).trans D.frozen.hole))
  refine ⟨?_,Function.update_self ..,?_,D.core_slots U,?_⟩
  · rw [Function.update_of_ne np];exact D.left (σ.apply_symm_apply p)
  · rw [Function.update_of_ne nm];exact D.right U (σ.apply_symm_apply m)
  intro i it ip _ im
  have pi : σ i ≠ p := fun eq => ip (σ.eq_symm_apply.mpr eq)
  have mi : σ i ≠ m := fun eq => im (σ.eq_symm_apply.mpr eq)
  have ti : σ i ≠ t := fun eq => it (σ.injective (eq.trans D.frozen.hole.symm))
  rw [Function.update_of_ne it,D.aside pi mi]
  exact U.bare _ (by simp [pi,mi,ti])

omit [Fintype I] [Fintype G] in
theorem bare_slots (U : PaidThree v C {p,t,m} O) (st : s ≠ t)
    (np : σ s ≠ p) (nm : σ s ≠ m) (nc : q ∉ C)
    (move : B = Function.update A s Q ∘ τ) (ft : τ t = t) (x : G) :
    Trident C (Function.update B t {q,x}) t
      (τ.symm (σ.symm p)) (τ.symm (σ.symm m)) (τ.symm s) P H Q := by
  let Z := Function.update B t ({q,x} : Finset G)
  have nt {i : I} (ne : i ≠ t) : τ.symm i ≠ t :=
    fun eq => ne ((τ.apply_symm_apply i).symm.trans ((congrArg τ eq).trans ft))
  have pos (i : I) (ne : i ≠ t) : Z (τ.symm i) = Function.update A s Q i := by
    simp [Z,move,nt ne]
  have side (i : I) (ne : σ i ≠ t) (ns : σ s ≠ σ i) : Z (τ.symm i) = A i := by
    rw [pos _ (fun eq => ne ((congrArg σ eq).trans D.frozen.hole))]
    exact Function.update_of_ne (fun eq => ns (congrArg σ eq.symm)) _ _
  have other (i) (it : i ≠ t) (ip : i ≠ τ.symm (σ.symm p))
      (im : i ≠ τ.symm (σ.symm m)) (is' : i ≠ τ.symm s) :
      ∃ y, y ∉ C ∧ Z i = {y} := by
    have ns : τ i ≠ s := fun eq => is' (τ.eq_symm_apply.mpr eq)
    have pp : σ (τ i) ≠ p := fun eq => ip (τ.eq_symm_apply.mpr (σ.eq_symm_apply.mpr eq))
    have mm : σ (τ i) ≠ m := fun eq => im (τ.eq_symm_apply.mpr (σ.eq_symm_apply.mpr eq))
    have tt : σ (τ i) ≠ t := fun eq =>
      it (τ.injective ((σ.injective (eq.trans D.frozen.hole.symm)).trans ft.symm))
    simp only [Z,Function.update_of_ne it,move,Function.comp_apply,Function.update_of_ne ns,
      D.aside pp mm]
    exact U.bare _ (by simp [pp,mm,tt])
  change Trident C Z t _ _ _ P H Q
  refine ⟨?_,?_,?_,?_,other⟩
  · rw [side _ (by simpa using (distinct U).1) (by simpa using np)]
    exact D.left (σ.apply_symm_apply p)
  · rw [side _ (by simpa using (distinct U).2.2.symm) (by simpa using nm)]
    exact D.right U (σ.apply_symm_apply m)
  · rw [pos _ st,Function.update_self]
  intro i hi
  by_contra h'
  push Not at h'
  by_cases it : i = t
  · exact nc (hi (by simp [Z,it]))
  obtain ⟨y,yc,eq⟩ := other i it h'.1 h'.2.1 h'.2.2
  exact yc (hi (by rw [eq];simp))

omit [Fintype I] [Fintype G] in
theorem bare_heads_old (U : PaidThree v C {p,t,m} O)
    (payP : Early.Guarded v O P) (payH : Early.Guarded v O H)
    (payQ : Early.Guarded v O Q)
    (move : B = Function.update A s Q ∘ τ) (ft : τ t = t)
    (i j : I) (jt : j ≠ t) : Heads v i (B j) (value v i (O i)) := by
  rw [move,Function.comp_apply]
  by_cases e : τ j = s
  · rw [e,Function.update_self];exact payQ i
  rw [Function.update_of_ne e]
  exact D.old_heads U payP payH _ (fun eq => jt (τ.injective (eq.trans ft.symm))) i

omit [Fintype G] in
/-- The candidate Q leaves x from the former pool. The actual source
singleton q is paired with x. After the increasing shift it still
pays the singleton head at every other receipt. -/
theorem bare_terminal (nn : ∀ i g, 0 ≤ v i g) (U : PaidThree v C {p,t,m} O)
    (S : Parts C P (insert x Q) H) (fresh : x ∉ Q)
    (payP : Early.Guarded v O P) (payH : Early.Guarded v O H)
    (payQ : Early.Guarded v O Q)
    (src : OuterSource v O t A s) (np : σ s ≠ p) (nm : σ s ≠ m)
    (sc : Slide v O t A B s Q) :
    ∃ q d e r, A s = {q} ∧ q ∉ C ∧
      Terminal v (Function.update B t {q,x}) t ∧
      Trident C (Function.update B t {q,x}) t d e r P H Q ∧
      (∀ i j, j ≠ t → Heads v i (Function.update B t {q,x} j) (value v i (O i))) := by
  obtain ⟨q,nc,eq⟩ := D.aside_mem U src.1 np nm
  obtain ⟨τ,pin,move⟩ := sc.route
  have st : s ≠ t := fun e => src.1 (e ▸ (.refl : Home v O t t))
  have head := D.bare_heads_old U payP payH payQ move pin.hole
  have tri := D.bare_slots U st np nm nc move pin.hole x
  have xc : x ∈ C := (S.cover x).mpr (Or.inr (Or.inl (mem_insert_self _ _)))
  have qx : q ≠ x := fun e => nc (e ▸ xc)
  obtain ⟨cov,uniq⟩ := D.full U S
  have total := release_count (counted cov uniq) eq st qx fresh move pin.hole
  have rising := D.rise.trans sc.better.rise
  have sourcePrice := (D.aside_whole src np nm).up sc.better.rise
  have old (i j : I) (jt : j ≠ t) :
      Heads v i (Function.update B t {q,x} j) (value v i (O i)) := by
    rw [Function.update_of_ne jt];exact head i j jt
  refine ⟨q,_,_,_,eq,nc,⟨found total,fun _ _ y => unique_of_count (total y).le,?_,?_⟩,tri,old⟩
  · intro i it j
    rw [Function.update_of_ne it]
    by_cases jt : j = t
    · rw [jt,Function.update_self]
      exact pair_heads nn ((atom_le nn _ (show q ∈ A s by rw [eq];simp)).trans (sourcePrice i))
        ((U.paid i x xc).trans (rising i))
    exact fun y hy => (old i j jt y hy).trans (rising i)
  refine ⟨σ s,?_⟩
  intro j y hy
  rw [Function.update_self]
  by_cases jt : j = t
  · rw [jt,Function.update_self]
    exact mono_value nn _ (erase_subset _ _)
  apply (old _ j jt y hy).trans
  rw [← D.aside np nm,eq]
  exact mono_value nn _ (by simp)

end Pose

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

/-- The high-P count covers both kinds of low pool and the padded
bare stop. The low-triple bill is only required if it is occupied. -/
theorem high_trident (F : Terminal v A t)
    (K : Trident C A t d e r P H Q)
    (old : ∀ i j, j ≠ t → Heads v i (A j) (value v i (O i)))
    (ph : v t h ≤ value v t P) (phead : Heads v t P (v t h))
    (hhead : e ≠ t → Heads v t H (v t h)) (bear : h ∈ H)
    (bill : r ≠ t → Heads v t Q (value v t P)) : False := by
  have atoms (i) (it : i ≠ t) (ir : i ≠ r) : Heads v t (A i) (v t h) := by
    by_cases he : i = e
    · subst i;rw [K.middle];exact hhead it
    by_cases hd : i = d
    · subst i;rw [K.left];exact phead
    obtain ⟨q,_,eq⟩ := K.other i it hd he ir
    rw [eq];exact bare_heads (L.trial.nn _ _)
  apply L.high_terminal F old K.core _ (by rwa [K.middle]) atoms
  intro i it
  rw [K.left]
  by_cases ir : i = r
  · subst i;rw [K.right];exact bill it
  exact fun y hy => (atoms _ it ir y hy).trans ph

end TwoLow

#print axioms Pose.bare_terminal
#print axioms TwoLow.high_trident

end
end EFXNPlusFive.CommonTopMenu
