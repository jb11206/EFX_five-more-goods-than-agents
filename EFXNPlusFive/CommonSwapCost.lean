import EFXNPlusFive.CommonSwapTicket

/-!
# The prepad test and exact two-centre totals [1545 §3]

A source label q cheap at m must already be dearer than h+w at p,
tested on the original two-sided assignment. The later comparison uses
this inequality only when q is padded at p. In the other two cases
the charged label is paid by sourcehood or privacy, respectively.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

namespace SwapPost
variable (s : SwapPost v C rank O p t m h u g a b x y w z B ρ V)
include s

theorem prepad (oj : Other p m j) (bare : V j = {q})
    (paid : ∀ i, Other p m i → v i q ≤ value v i (V i))
    (below : v m q ≤ v m z) :
    value v p {h,w} < v p q := by
  have st := s.toSwapTable
  have high : v p h ≤ value v p {h,w} := atom_le s.trial.nn _ (by simp)
  exact lt_of_not_ge fun no => s.trial.no (keep_bare s.trial.nn s.flip.rack oj bare
    st.six.skip.1 st.six.skip.2
    (fun i => s.highest.best i _ st.yc) (fun _ => le_rfl) (fun i => s.highest.best i _ st.wc)
    paid ⟨high,Heads.raise st.cheap high⟩ st.mz no below)

theorem post_cost (hi : Home v O t i ∨ i = p) (e : G) :
    Pays v (fun i => v i h) (insert w (({b,g,x} : Finset G).erase e)) i (value v i {h,w}) :=
  ⟨atom_le s.trial.nn _ (by simp), heads_of_ge s.trial.nn
    ((mono_value s.trial.nn _ (insert_subset_insert w (erase_subset _ _))).trans (s.four_low hi))⟩

theorem centre_cost (he : e ∈ ({b,g,x} : Finset G)) (oj : Other p m j) (bare : V j = {q})
    (paid : ∀ i, Other p m i → v i q ≤ value v i (V i))
    (actual : Rack v (fun i => v i h) (insert w (({b,g,x} : Finset G).erase e)) p m {q,e,z} A)
    (gain : ∀ i, Other p m i → value v i (V i) ≤ value v i (A i)) : False := by
  have st := s.toSwapTable
  have nn := s.trial.nn
  have vacant := s.unused oj bare
  have qz : q ≠ z := fun eq => vacant (by rw [eq];simp)
  have qe : q ≠ e := fun eq => vacant
    (mem_insert_of_mem (mem_insert_of_mem (eq.symm ▸ he)))
  have ze := st.zn (s.inB he)
  have cap (i : I) := s.highest.best i e (s.inB he)
  have pH := s.post_cost (.inr rfl) e
  have pz := pH.mono st.pW.le
  have mz := (s.post_cost (.inl s.hm) e).mono st.mW.le
  have qpaid (i : I) (hi : Other p m i) := (paid i hi).trans (gain i hi)
  apply s.trial.no
  by_cases below : v m q ≤ v m z
  · have big := s.prepad oj bare paid below
    exact singleton_and_pad nn actual.flip qz.symm ze cap mz (pH.mono big.le) below
      (fun i hi => qpaid i hi.symm)
  have above := (lt_of_not_ge below).le
  by_cases low : v p q ≤ v p z
  · exact singleton_and_pad nn actual qz.symm ze cap pz (mz.mono above) low qpaid
  have swap : ({q,e,z} : Finset G) = {z,e,q} := by
    ext c; simp only [mem_insert,mem_singleton];tauto
  rw [swap] at actual
  have big := (lt_of_not_ge low).le
  exact singleton_and_pad nn actual qz qe cap (pz.mono big) mz big
    (fun i hi => (s.zpaid i hi).trans (gain i hi))

theorem outside (d : SwapPath v V p m (ρ.symm p) k σ {h,y})
    (he : e ∈ ({b,g,x} : Finset G))
    (bank : ∀ i, Other p m i →
      Heads v i (insert w (({b,g,x} : Finset G).erase e)) (value v i (V i)))
    (xi : InX v O p t i)
    (inside : Walk (Away v O t B) (ρ.symm p) i →
      value v i (insert w (({b,g,x} : Finset G).erase e)) ≤ value v i (V i)) :
    value v i (insert w (({b,g,x} : Finset G).erase e)) ≤ value v i (V i) := by
  apply le_of_not_gt
  intro bid
  have no := fun path => bid.not_ge (inside path)
  obtain ⟨j,τ,q,oj,bare,paid,keep,path⟩ := s.exterior_path xi no d bid.le
  obtain ⟨A,actual,gain⟩ := s.replacement d he oj bare keep bank path
  exact s.centre_cost he oj bare paid actual gain

#print axioms outside

end SwapPost
end EFXNPlusFive.CommonTopMenu
