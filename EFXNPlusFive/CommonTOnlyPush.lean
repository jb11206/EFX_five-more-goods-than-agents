import EFXNPlusFive.CommonTOnlySponsor

/-! An originally demanded b+d pair rules out h+f funding the
same private first label for every distinct f in the triple. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G}
  {p t m i k r : I} {rank : I → ℕ} {h u g z a b d f : G}

theorem TwoLow.exterior_pair_push (s : TwoLow v C rank O p t m h u g)
    (hm : Home v O t m) (off : ¬ Home v O t i)
    (rr : r ∉ ({p,t,m} : Finset I)) (zc : z ∉ C) (zr : O r = {z})
    (ri : Home v O r i) (first : Arc v O p r) (quiet : ∀ l, l ≠ p → v l z ≤ value v l (O l))
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (iBid : value v i (O i) < value v i {a,u})
    (dt : d ∈ O t) (kz : TOnly v O p t m k)
    (kBid : value v k (O k) < value v k {b,d})
    (ft : f ∈ O t) (fd : f ≠ d) :
    value v m {h,f} ≤ v m z := by
  apply (lt_of_not_ge ?_).le
  intro cost
  have S := s.exterior_parts ha hb ab
  have thenC (x : G) (hx : x ∈ insert b (O t)) : x ∈ C := (S.cover x).2 (.inr (.inl hx))
  have bd : b ≠ d := fun e => (distinct s.paid).1 (s.paid.unique _ _ _ hb (e.symm ▸ dt))
  have au : a ≠ u := fun e => (distinct s.paid).2.1 (s.paid.unique _ _ _ ha (e.symm ▸ s.at_u))
  have hf : h ≠ f := fun e => (distinct s.paid).2.2 (s.paid.unique _ _ _ ft (e ▸ s.at_m))
  have Ksub : ({a,u} : Finset G) ⊆ {a,u} := Subset.refl _
  have Jsub : ({b,d} : Finset G) ⊆ insert b (O t) := by simp [insert_subset,dt]
  have gp : g ∉ O t := s.spare.free t
  have gb : g ≠ b := fun e => s.spare.free p (e.symm ▸ hb)
  have fg : f ≠ g := fun e => gp (e ▸ ft)
  have hx : h ∉ ({b,d} : Finset G) :=
    fun inside => S.th h (Jsub inside) (mem_insert_self ..)
  have fx : f ∉ ({b,d} : Finset G) := by
    have fb : f ≠ b := fun e => (distinct s.paid).1 (s.paid.unique _ _ _ hb (e ▸ ft))
    simp [fb,fd]
  have gK : g ∉ ({a,u} : Finset G) :=
    fun inside => S.ph g inside (mem_insert_of_mem (mem_singleton_self _))
  have Kpair := card_pair au
  have Jpair := card_pair bd
  have Hpair := card_pair hf
  have patch : Patch C {a,u} {b,d} {h,f} := by
    refine ⟨⟨Kpair.ge,fun x hx => (S.cover x).2 (.inl hx)⟩,
      ⟨Jpair.ge,fun x hx => thenC x (Jsub hx)⟩,
      ⟨Hpair.ge,by simp [insert_subset,s.highest.label,thenC f (mem_insert_of_mem ft)]⟩,
      fun x inK inJ => S.pt x inK (Jsub inJ),?_,?_⟩
    · intro x hK hH
      rcases mem_insert.mp hH with rfl|xx
      · exact S.ph _ hK (mem_insert_self ..)
      exact S.pt x hK (mem_insert_of_mem ((mem_singleton.mp xx).symm ▸ ft))
    intro x xJ xH
    rcases mem_insert.mp xH with rfl|xx
    · exact hx xJ
    exact fx ((mem_singleton.mp xx) ▸ xJ)
  have lead : value v p (O p) ≤ v p z := by
    exact (show value v p (O p) < v p z by simpa [Arc,zr,value] using first).le
  have pv : v p z ≤ value v p ({z,g} : Finset G) := atom_le s.trial.nn p (mem_insert_self ..)
  have ph := ((s.paid.paid p h s.highest.label).trans lead).trans pv
  have mH := atom_le s.trial.nn m (mem_insert_self h ({f} : Finset G))
  have cover (l : I) {w : ℝ} (hz : v l z ≤ w) (hh : v l h ≤ w) :
      ∀ x ∈ insert z C, v l x ≤ w := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hz
    exact (s.highest.best l x hx).trans hh
  exact s.exterior_private_four hm off rr zc zr ri kz iBid.le kBid.le patch ⟨Kpair,Jpair,Hpair⟩
    s.spare.mem gK (by simp [gb,show g ≠ d from fun e => gp (e.symm ▸ dt)]) (by simp [s.hg.symm,fg.symm])
    (cover p pv ph) (cover m cost mH)
    (fun l lp _ => cover l (quiet l lp) (s.paid.paid l h s.highest.label))

#print axioms TwoLow.exterior_pair_push
end EFXNPlusFive.CommonTopMenu
