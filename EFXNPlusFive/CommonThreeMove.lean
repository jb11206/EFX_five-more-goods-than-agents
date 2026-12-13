import EFXNPlusFive.CommonThreeRack

/-! Physical replacement and relocation on the three-vacancy rack.
Neither the source nor its replacement sits in a central slot. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M U F : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s α : G}

namespace ThreeRack
variable (R0 : ThreeRack v h D p t m U V)
include R0

theorem switch (hr : OffThree p t m r) (σ : Equiv.Perm I)
    (fp : σ p = p) (fm : σ m = m) (ft : σ t = t)
    (Y F : Finset G)
    (part : ∀ x, (x ∈ U ∨ x ∈ V r) ↔ (x ∈ F ∨ x ∈ Y))
    (disj : ∀ x ∈ Y, x ∉ F)
    (shape : Regular v (fun i => v i h) D Y)
    (gain : ∀ i, OffThree p t m i → value v i (V i) ≤ value v i (switched V σ r Y i)) :
    ThreeRack v h D p t m F (switched V σ r Y) := by
  have move (i) (hi : OffThree p t m i) : OffThree p t m (σ i) :=
    ⟨⟨fun e => hi.1.1 (σ.injective (e.trans fp.symm)),fun e => hi.1.2 (σ.injective (e.trans fm.symm))⟩,
     fun e => hi.2 (σ.injective (e.trans ft.symm))⟩
  have back (i) (hi : OffThree p t m i) : OffThree p t m (σ.symm i) :=
    ⟨⟨fun e => hi.1.1 ((σ.apply_symm_apply i).symm.trans ((congrArg σ e).trans fp)),
      fun e => hi.1.2 ((σ.apply_symm_apply i).symm.trans ((congrArg σ e).trans fm))⟩,
     fun e => hi.2 ((σ.apply_symm_apply i).symm.trans ((congrArg σ e).trans ft))⟩
  have out (j) (hj : OffThree p t m j) (ne : j ≠ r) (x : G) (hx : x ∈ V j) :
      x ∉ F ∧ x ∉ Y := by
    have no : ¬ (x ∈ F ∨ x ∈ Y) := by
      intro yes
      rcases (part x).mpr yes with hu | hs
      · exact R0.free j hj.1 hj.2 x hx hu
      exact ne (R0.uniq j r hj.1 hr.1 hj.2 hr.2 x hx hs)
    exact ⟨fun hg => no (Or.inl hg),fun hg => no (Or.inr hg)⟩
  refine ⟨R0.sep,R0.vacant,?_,?_,?_,?_,fun i hi it => (R0.paid i hi it).mono (gain i ⟨hi,it⟩)⟩
  · intro g hg
    by_cases hy : g ∈ Y
    · exact ⟨σ.symm r,(back r hr).1,(back r hr).2,by simpa [switched] using hy⟩
    have absent : ¬ (g ∈ U ∨ g ∈ V r) :=
      fun yes => hy (((part g).mp yes).resolve_left hg)
    obtain ⟨j,hj,jt,hx⟩ := R0.cover g (fun u => absent (Or.inl u))
    have ne : j ≠ r := fun e => absent (Or.inr (e ▸ hx))
    have n := back j ⟨hj,jt⟩
    exact ⟨σ.symm j,n.1,n.2,by simpa [switched,ne] using hx⟩
  · intro i hi it x hx
    by_cases hit : σ i = r
    · exact disj x (by simpa [switched,hit] using hx)
    exact (out _ (move i ⟨hi,it⟩) hit x (by simpa [switched,hit] using hx)).1
  · intro i j hi hj it jt x hx hy
    have mi := move i ⟨hi,it⟩
    have mj := move j ⟨hj,jt⟩
    apply σ.injective
    by_cases hit : σ i = r
    · by_cases hit' : σ j = r
      · exact hit.trans hit'.symm
      exact ((out _ mj hit' x (by simpa [switched,hit'] using hy)).2
        (by simpa [switched,hit] using hx)).elim
    by_cases hit' : σ j = r
    · exact ((out _ mi hit x (by simpa [switched,hit] using hx)).2
        (by simpa [switched,hit'] using hy)).elim
    exact R0.uniq _ _ mi.1 mj.1 mi.2 mj.2 x
      (by simpa [switched,hit] using hx) (by simpa [switched,hit'] using hy)
  intro i hi it
  by_cases hit : σ i = r
  · simpa [switched,hit] using shape
  have mi := move i ⟨hi,it⟩
  simpa [switched,hit] using R0.shape _ mi.1 mi.2

theorem retag (absent : ∀ i, OffThree p t m i → V i ≠ D)
    (paid : ∀ i, OffThree p t m i → Heads v i J (value v i (V i))) :
    ThreeRack v h J p t m U V := by
  refine ⟨R0.sep,R0.vacant,R0.cover,R0.free,R0.uniq,?_,?_⟩
  · exact fun i oi it => .inr ((R0.shape i oi it).resolve_left (absent i ⟨oi,it⟩))
  exact fun i oi it => ⟨(R0.paid i oi it).1,paid i ⟨oi,it⟩⟩

theorem place_t (T F : Finset G) (part : ∀ x, x ∈ U ↔ x ∈ F ∨ x ∈ T)
    (disj : ∀ x ∈ T, x ∉ F) (shape : Regular v (fun i => v i h) D T)
    (pay : Pays v (fun i => v i h) D t (value v t T)) :
    Rack v (fun i => v i h) D p m F (swapIn V t T) := by
  refine ⟨R0.sep,?_,?_,?_,?_,?_⟩
  · intro x xf
    by_cases xu : x ∈ U
    · exact ⟨t,R0.vacant,by rw [swapIn_self];exact ((part x).mp xu).resolve_left xf⟩
    obtain ⟨r,ok,rt,xr⟩ := R0.cover x xu
    exact ⟨r,ok,by rwa [swapIn_off _ rt]⟩
  · intro i hi x hx
    by_cases it : i = t
    · exact disj x (by rwa [it,swapIn_self] at hx)
    exact fun xf => R0.free i hi it x (by rwa [swapIn_off _ it] at hx) ((part x).mpr (.inl xf))
  · intro i j hi hj x xi xj
    by_cases it : i = t
    · by_cases jt : j = t
      · exact it.trans jt.symm
      rw [it,swapIn_self] at xi
      rw [swapIn_off _ jt] at xj
      exact (R0.free j hj jt x xj ((part x).mpr (.inr xi))).elim
    rw [swapIn_off _ it] at xi
    by_cases jt : j = t
    · rw [jt,swapIn_self] at xj
      exact (R0.free i hi it x xi ((part x).mpr (.inr xj))).elim
    rw [swapIn_off _ jt] at xj
    exact R0.uniq _ _ hi hj it jt _ xi xj
  · intro i hi
    by_cases it : i = t
    · rw [it,swapIn_self];exact shape
    rw [swapIn_off _ it];exact R0.shape i hi it
  intro i hi
  by_cases it : i = t
  · rw [it,swapIn_self];exact pay
  rw [swapIn_off _ it];exact R0.paid i hi it

end ThreeRack
end EFXNPlusFive.CommonTopMenu
