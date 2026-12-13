import EFXNPlusFive.CommonHighPrice

/-!
# A simultaneous pair of arm guards contradicts the threshold

Put T on the original p path and replace the surviving exterior ticket
by the actual three-label slot P+g. The comparison counts only exterior
rows, not the rows of the p path used to move T.
-/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
open EFXNPlusFive.Quartet (Walk Clear route)
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C D J : Finset G} {O A B F : I → Finset G}
  {h u g a b x y z : G} {p t m k i j d : I} {rank : I → ℕ} {σ τ : Equiv.Perm I}
  {Y : I → Prop} {X : Finset I}

namespace Frame
variable (s : Frame v C rank O p t m k h u g)
include s

theorem old_two (cmp : Comparison v h C D F d Y X (fun i => ¬ Home v O p i) O)
    (used : ∃ i ∈ X, i ≠ d) : Two F C X := by
  have clr : Clear (OnSide (fun i => ¬ Home v O p i) (Arc v O)) := by
    intro S hS
    obtain ⟨i,hi,src⟩ := s.trial.clear S hS
    exact ⟨i,hi,fun j hj he => src j hj he.2.2⟩
  by_contra small
  obtain ⟨i,zi,src,j,_,z,_,zc,eq⟩ := cmp.bare_source small used clr
  have source : Source v O i := by
    intro l
    by_cases hl : Home v O p l
    · exact le_of_not_gt fun edge => zi (show Walk (Arc v O) p i from
        Relation.ReflTransGen.tail hl edge)
    exact src l hl
  exact zc ((s.paid.active i (s.trial.source_active source)).2 (by rw [eq];simp))

theorem t_out : ¬ Home v O p t := by
  obtain ⟨_,_,_,_,_,path,out,_⟩ := s.layout.low_sources
  exact fun pt => out (pt.trans path)

theorem one_hole (q : F d = insert g (O p)) (out : ¬ Home v O p d)
    (unique : ∀ i j z, z ∈ F i → z ∈ F j → i = j)
    (pure : ∀ i, ¬ Home v O p i → i ≠ d →
      ∃ j z, ¬ Home v O p j ∧ z ∉ C ∧ O j = {z} ∧ F i = {z})
    (seats : ∀ i, i ≠ d → Can v h (O t) F d i i)
    (no : ∀ τ : Equiv.Perm I, (∀ i, Can v h (O t) F d i (τ i)) → False) :
    False := by
  obtain ⟨X,r⟩ := create (Can v h (O t) F d) (fun i => ¬ Home v O p i) d out seats no
  have stock (j : I) (hj : j ∈ X) (nc : ¬ F j ⊆ C) :
      ∃ i z, ¬ Home v O p i ∧ z ∈ F j ∧ z ∉ C ∧ O i = {z} := by
    have jd : j ≠ d := fun e => nc (by rw [e,q];exact s.parts.swap.core_middle)
    obtain ⟨i,z,off,zc,old,pick⟩ := pure _ (r.region j hj) jd
    exact ⟨i,z,off,by simp [pick],zc,old⟩
  have cmp : Comparison v h C (O t) F d (fun i => ¬ Home v O p i) X
      (fun i => ¬ Home v O p i) O :=
    ⟨s.trial.nn,r,unique,fun _ hi => hi,fun j hj _ => r.region j hj,stock,
      fun i _ => s.setup.cap i,.inl (fun i _ => s.paid.efx i t)⟩
  obtain ⟨_,_,a,ha,i,_,off,_,bid,_⟩ := s.layout.low_sources
  have more : value v i (O i) ≤ value v i (F d) := by
    rw [q]
    exact bid.le.trans (mono_value s.trial.nn i
      (insert_subset (mem_insert_of_mem ha) (singleton_subset_iff.mpr (mem_insert_self _ _))))
  have used := cmp.enter off r.start more
  obtain ⟨j,hj,l,hl,ne,cj,cl⟩ := s.old_two cmp ⟨i,used⟩
  have core (i : I) (hi : i ∈ X) (hc : F i ⊆ C) : i = d := by
    by_contra id'
    obtain ⟨_,_,_,zc,_,pick⟩ := pure _ (r.region _ hi) id'
    exact zc (hc (by simp [pick]))
  exact ne ((core j hj cj).trans (core l hl cl).symm)

theorem simultaneous (pose : Pose v O t p m J (O m) A σ)
    (whole : ∀ a ∈ O p, Whole v A {a,g}) : False := by
  obtain ⟨ρ,r⟩ := route (show Clear (Arrow v O) from s.trial.clear) s.path
  let d := σ.symm t
  let Q := insert g (O p)
  let V := board O t p m Q (O t) (O m)
  let F := V ∘ (ρ.trans σ)
  have sd : σ d = t := σ.apply_symm_apply _
  have out : ¬ Home v O p d := by
    intro hd
    have eq : t = d := sd.symm.trans (pose.frozen d hd)
    exact s.t_out (eq.symm ▸ hd)
  have fixed (i : I) (hi : ¬ Home v O p i) : ρ i = i :=
    by_contra fun ne => hi (r.along i ne).1
  have q : F d = Q := by simp [F,V,fixed d out,sd,board]
  have take : F k = O t := by simp [F,V,r.endslot,pose.frozen.hole,board,(distinct s.paid).1]
  have held (i : I) (hi : ¬ Home v O p i) (id' : i ≠ d) :
      F i = A i ∧ ∃ j z, ¬ Home v O p j ∧ z ∉ C ∧ O j = {z} ∧ F i = {z} := by
    have zi := pose.frozen.out hi
    have it : σ i ≠ t := fun e => id' (σ.injective (e.trans sd.symm))
    have ip : σ i ≠ p := fun e => zi (e.symm ▸ (.refl : Home v O p p))
    have im : σ i ≠ m := fun e => zi (e.symm ▸ s.inside)
    have eq : F i = O (σ i) := by simp [F,V,fixed i hi,board,it,ip,im]
    obtain ⟨z,zc,old⟩ := s.paid.bare (σ i) (by simp [it,ip,im])
    exact ⟨eq.trans (pose.aside it im).symm,_,z,zi,zc,old,eq.trans old⟩
  have rise (i : I) (id' : i ≠ d) (ik : i ≠ k) : value v i (A i) ≤ value v i (F i) := by
    by_cases hi : Home v O p i
    · have ip : ρ i ≠ p := fun e => ik (ρ.injective (e.trans r.endslot.symm))
      have hr : Home v O p (ρ i) := by
        rcases r.loose i ik with fix|edge
        · rwa [fix]
        exact hi.tail edge
      have it : ρ i ≠ t := fun e => s.t_out (e ▸ hr)
      have old : F i = O (ρ i) := by
        simp only [F,V,Function.comp_apply,Equiv.trans_apply,pose.frozen _ hr,board,
          ite_eq_right it,ite_eq_right ip]
        by_cases im : ρ i = m <;> simp [im]
      rw [old,pose.home i hi]
      rcases r.loose i ik with eq|edge
      · rw [eq]
      exact le_of_lt edge
    rw [(held _ hi id').1]
  have seats (i : I) (id' : i ≠ d) : Can v h (O t) F d i i := by
    unfold Can
    rw [q]
    by_cases ik : i = k
    · rw [ik,take]
      exact ⟨s.high,self_heads s.trial.nn _ _,fun y hy => (s.all_heads y hy).trans s.high⟩
    have gain := rise i id' ik
    have better := (pose.rise i).trans gain
    exact ⟨(s.setup.cap i).trans better,fun y hy => (s.paid.efx i t y hy).trans better,
      pad_heads s.trial.nn s.pair ((s.psource i).trans better)
        (fun y hy => (whole y hy i).trans gain)⟩
  obtain ⟨all,uniq⟩ := board_real s.setup.state.paid s.parts
  have cov (y : G) : ∃ i, y ∈ F i := by
    obtain ⟨i,hi⟩ := all y
    exact ⟨(ρ.trans σ).symm i,by simpa [F,V] using hi⟩
  have unique (i j : I) (z : G) (hi : z ∈ F i) (hj : z ∈ F j) : i = j :=
    (ρ.trans σ).injective (uniq _ _ _ hi hj)
  have sh (j : I) : F j = O t ∨ F j = F d ∨ F j = O m ∨ ∃ y, F j = {y} := by
    let l := σ (ρ j)
    change V l = O t ∨ V l = F d ∨ V l = O m ∨ ∃ y, V l = {y}
    unfold V board
    split
    · exact .inr (.inl q.symm)
    split
    · exact .inl rfl
    split
    · exact .inr (.inr (.inl rfl))
    next lt lp lm =>
      obtain ⟨z,_,old⟩ := s.paid.bare l (by simp [lt,lp,lm])
      exact .inr (.inr (.inr ⟨z,old⟩))
  exact s.one_hole q out unique (fun i hi id' => (held i hi id').2) seats
    (s.setup.no_full cov unique sh)

end Frame
#print axioms Frame.simultaneous
end EFXNPlusFive.CommonHigh
