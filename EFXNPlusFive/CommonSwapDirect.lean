import EFXNPlusFive.CommonSwapPrice

/-!
# The direct three-packet test at any winning orientation [1547]

If t wants a small u-pair, promoting t to the whole N triple forces p
strictly to prefer N to h+a. To make this a literal physical test, carry
the actual z at m, leaving exactly p,t empty and the eight core labels
distributed over B and the five unassigned labels.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

theorem stage_rotate (st : Stage D P p m t B) :
    Stage D P p t m B := by
  refine ⟨st.vacant.1.symm,⟨st.sep.symm,st.vacant.2.symm⟩,?_,?_,?_,?_,?_⟩
  · intro c hc
    obtain ⟨i,hi,it,hc⟩ := st.cover c hc
    exact ⟨i,⟨hi.1,it⟩,hi.2,hc⟩
  · exact fun i hi im => st.free _ ⟨hi.1,im⟩ hi.2
  · exact fun i j hi hj im jm => st.uniq _ _ ⟨hi.1,im⟩ ⟨hj.1,jm⟩ hi.2 hj.2
  · exact fun i hi im => st.shape _ ⟨hi.1,im⟩ hi.2
  obtain ⟨i,hi,it,eq⟩ := st.actual
  exact ⟨i,⟨hi.1,it⟩,hi.2,eq⟩

def NonCentral (v : I → G → ℝ) (O : I → Finset G) (p t : I) (x u : G) : Prop :=
  ∀ i, i ≠ p → i ≠ t → ∀ y ∈ (O t).erase x, value v i {u,y} ≤ value v i (O i)

namespace SwapTable
variable (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
include s

theorem unshifted (bill : NonCentral v O p t x u)
    (want : value v t (O t) ≤ value v t {u,y}) :
    value v p {h,a} < value v p {u,y,w} := by
  have nn := s.trial.nn
  let price := fun i => if i = m then v i z else desk v O B p i
  have tr : Travel v price B p t m m (Equiv.refl I) := by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i hi im
    simp [price,desk,im,hi.1]
  have pay (i : I) (hi : Other p t i) : Pays v (fun j => v j h) {b,g,x} i (price i) := by
    by_cases im : i = m
    · simpa [price,im] using s.mz
    simpa [price,im] using s.bills i ⟨hi.1,im⟩
  have used := (stage_rotate s.stage).install tr pay {z} {h,a,u,y,w}
    (by intro q; simp only [mem_insert,mem_singleton]; tauto)
    (by intro q hq; rw [mem_singleton.mp hq]; simp [s.zn s.highest.label,s.zn s.ac,
      s.zn s.uc,s.zn s.yc,s.zn s.wc]) (.inr (.inl ⟨z,rfl⟩)) (by simp [price,value])
  have tN := want.trans (mono_value nn t (show ({u,y} : Finset G) ⊆ {u,y,w} by simp [insert_subset]))
  have tH := ((s.toTwoLow.inside_setup s.hm).cap t).trans tN
  have pH : v p h ≤ value v p {h,a} := atom_le nn p (by simp)
  have ha {i : I} {l : ℝ} (h' : v i h ≤ l) := pair_heads nn h' ((s.highest.best i _ s.ac).trans h')
  apply lt_of_not_ge
  intro big
  apply s.trial.no
  refine used.rack.finish nn {h,a} {u,y,w} ?_ ?_
    ⟨pH, Heads.raise s.cheap pH⟩
    ⟨tH, Heads.raise (s.charged t) (by rw [s.pose.home t .refl];exact tN)⟩
    (heads_of_ge nn big) (ha tH) ?_
  · intro q; simp only [mem_insert,mem_singleton]; tauto
  · intro q hq
    rcases mem_insert.mp hq with eq|eq
    · rw [eq];simp [s.toTwoLow.hu,s.hy,s.rev.hy]
    rw [mem_singleton.mp eq];simp [s.ua.symm,s.ay,s.rev.ay]
  intro i hi
  refine ⟨ha (used.rack.paid i hi).1,Heads.raise ?_ (used.gain i hi)⟩
  by_cases im : i = m
  · simpa [price,im] using s.at_M
  have up : value v i (O i) ≤ price i := by simpa [price,im] using s.bigger i ⟨hi.1,im⟩
  exact Heads.raise (s.head_N (s.pair_old i) (bill i hi.1 hi.2 y s.ye)
    (bill i hi.1 hi.2 w s.we)) up

#print axioms unshifted

end SwapTable
end EFXNPlusFive.CommonTopMenu
