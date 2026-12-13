import EFXNPlusFive.CommonRivalData
import EFXNPlusFive.CommonRemount

/-! [1237] Choose the best actual private start at the p row and optimise the corresponding interior ticket independently. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

variable {ρ : Equiv.Perm I} {l : I} {f n : G} {M K T : Finset G}

namespace Starting

omit [Fintype I] [DecidableEq I] in
theorem best (p : I) (yes : ∃ d f, Starting v O t m a u d f) :
    ∃ d f, Starting v O t m a u d f ∧
      ∀ d' f', Starting v O t m a u d' f' → v p f' ≤ v p f := by
  classical
  let pool := univ.filter fun f => ∃ d, Starting v O t m a u d f
  have ne : pool.Nonempty := by
    obtain ⟨d,f,s⟩ := yes
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,d,s⟩⟩
  obtain ⟨f,hf,hi⟩ := exists_max_image pool (v p) ne
  obtain ⟨d,atd⟩ := (mem_filter.mp hf).2
  exact ⟨d,f,atd,fun i y start => hi _ (mem_filter.mpr ⟨mem_univ _,i,start⟩)⟩

theorem chosen (U : Starting v O t m a u d f) (S : Trial v C rank {p,t,m} O) :
    ∃ δ, Chosen v O d (InsideY v O t m) (fun Q => Q = {a,u}) {a,u} δ := by
  obtain ⟨hd,l,_,path,bid⟩ := U.path
  have clear : Clear (YArrow v O t m) := by
    intro X hn
    obtain ⟨i,hi,src⟩ := S.clear X hn
    exact ⟨i,hi,fun j hj e => src j hj e.2.2⟩
  obtain ⟨τ,rt⟩ := route clear path
  have run : Mount v O d (InsideY v O t m) (fun Q => Q = {a,u}) {a,u} τ := by
    refine ⟨rfl,?_,?_⟩
    · intro i out
      by_contra ne
      have pref := (rt.along i ne).1
      cases pref with
      | refl => exact out hd
      | tail _ e => exact out e.2.1
    intro i
    by_cases il : i = l
    · subst i
      right
      rwa [seated_at rt.endslot]
    have off : τ i ≠ d := fun eq => il (τ.injective (eq.trans rt.endslot.symm))
    rcases rt.loose i il with eq|e
    · exact .inl ⟨eq,fun h => off (eq.trans h)⟩
    exact .inr (by rw [seated_off off];exact e.2.2)
  obtain ⟨T,δ,choice⟩ := choose_mount ⟨_,τ,run⟩
  have eq : T = {a,u} := choice.ok
  subst T
  exact ⟨δ,choice⟩

omit [Fintype G] in
theorem clear_y (still : Still v O t A)
    (run : Chosen v O d (InsideY v O t m) (fun Q => Q = {a,u}) {a,u} σ) :
    Clear (OnSide (InsideY v O t m) (Arc v (switched A σ d {a,u}))) := by
  have eq (l : I) (yl : InsideY v O t m l) :
      switched A σ d {a,u} l = seated O d {a,u} σ l := by
    by_cases last : σ l = d
    · rw [seated_at last];simp [switched,last]
    rw [seated_off last]
    simp [switched,last,still _ (run.stays _ yl).1]
  intro X hn
  obtain ⟨l,hl,src⟩ := run.clear X hn
  refine ⟨l,hl,?_⟩
  intro i hi e
  refine src i hi ⟨e.1,e.2.1,?_⟩
  rw [Arc,← eq i e.1,← eq l e.2.1]
  exact e.2.2

end Starting
#print axioms Starting.chosen
#print axioms Starting.best
#print axioms Starting.clear_y
end
end EFXNPlusFive.CommonTopMenu
