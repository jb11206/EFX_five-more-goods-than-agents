import EFXNPlusFive.CommonSwapFace

/-!
# Two genuine paths and the surviving second delivery [1545 §3]

The first high path may enter the inner side. The absence of a return
edge, rather than an imposed separation of the two sides, ensures that
it cannot touch any predecessor of an exterior request outside its cone.
The second path is applied to the actual map after the first shift.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

namespace SwapPath

theorem walk (d : SwapPath v V p m r k σ D) :
    Walk (OnSide (Other p m) (Arc v V)) r k := by
  by_cases eq : r = k
  · rw [eq]
  exact (d.path.along k (by rw [d.path.endslot];exact eq)).1

theorem unchanged (d : SwapPath v V p m r k σ D)
    (no : ¬ Walk (OnSide (Other p m) (Arc v V)) r i) :
    switched V σ r D i = V i := by
  have same : σ i = i := by_contra (fun e' => no (d.path.along i e').1)
  have ne : i ≠ r := fun eq => no (by rw [eq])
  simp [switched,same,ne]

theorem separate (d : SwapPath v V p m r k σ D) (e : SwapPath v V p m j i τ J)
    (no : ¬ Walk (OnSide (Other p m) (Arc v V)) r i) :
    switched V σ r D j = V j ∧ Delivery v (switched V σ r D) p m j i τ J := by
  refine ⟨d.unchanged (fun reach => no (reach.trans e.walk)), e.grant.fp,e.grant.fm,
    e.grant.last,?_,?_⟩
  · intro l lo li
    by_cases eq : τ l = l
    · rw [eq]
    have ne : τ (τ l) ≠ τ l := fun he => eq (τ.injective he)
    rw [d.unchanged (fun reach => no (reach.trans (e.path.along l eq).2)),
      d.unchanged (fun reach => no (reach.trans (e.path.along _ ne).2))]
    exact e.grant.along _ lo li
  rw [d.unchanged no];exact e.grant.terminal

end SwapPath

namespace SwapPost
variable (s : SwapPost v C rank O p t m h u g a b x y w z B ρ V)
include s

theorem reach_back (xi : InX v O p t i)
    (reach : Walk (OnSide (Other p m) (Arc v V)) j i) :
    InX v O p t j ∧ Walk (Away v O t B) j i := by
  induction reach with
  | refl => exact ⟨xi,.refl⟩
  | @tail r l _ edge ih =>
    have xr := s.shut r l edge.1 xi edge.2.2
    obtain ⟨xj,path⟩ := ih xr
    have jump := edge.2.2
    rw [Arc,s.fixed r xr,s.fixed l xi] at jump
    exact ⟨xj,path.tail ⟨xr.2,xi.2,jump⟩⟩

theorem exterior_path (xi : InX v O p t i)
    (no : ¬ Walk (Away v O t B) (ρ.symm p) i)
    (d : SwapPath v V p m (ρ.symm p) k σ {h,y})
    (high : value v i (V i) ≤ value v i J) :
    ∃ j τ q, Other p m j ∧ V j = {q} ∧
      (∀ l, Other p m l → v l q ≤ value v l (V l)) ∧
      switched V σ (ρ.symm p) {h,y} j = {q} ∧
      Delivery v (switched V σ (ρ.symm p) {h,y}) p m j i τ J := by
  obtain ⟨j,τ,_,way⟩ := swap_path (fun _ hi => hi) (fun _ _ hi _ _ => hi) s.clear
    (s.toSwapTable.cone.away xi).1 high
  have no' : ¬ Walk (OnSide (Other p m) (Arc v V)) (ρ.symm p) i :=
    fun reach => no (s.reach_back xi reach).2
  obtain ⟨xj,_⟩ := s.reach_back xi way.walk
  obtain ⟨keep,last⟩ := d.separate way no'
  obtain ⟨oj,jt⟩ := s.toSwapTable.cone.away xj
  rcases s.toSwapTable.stage.shape j oj jt with act|⟨q,hq⟩
  · have same := s.rack.uniq _ _ oj d.src b (by rw [s.fixed _ xj,act];simp) (by rw [s.active];simp)
    exact (no' (same ▸ way.walk)).elim
  have actual := (s.fixed _ xj).trans hq
  refine ⟨j,τ,q,oj,actual,?_,keep.trans actual,last⟩
  intro l lo
  simpa only [actual,value,sum_singleton] using way.paid l lo

#print axioms exterior_path

end SwapPost
end EFXNPlusFive.CommonTopMenu
