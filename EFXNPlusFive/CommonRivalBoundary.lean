import EFXNPlusFive.CommonRivalTerminal

/-! The padded-terminal count [1213] §3. The old slot of the newly
padded label is forced out of the original p cone, including the case
when the high pair and the old active triple travel on the route. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W V : I → Finset G} {C P T M J K U D N : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d l : I} {σ τ ρ : Equiv.Perm I}


namespace Wake
theorem boundary (s : Trial v C rank {p,t,m} O)
    (arena : Arena v (fun i => v i h) D W p)
    (basic : ∀ j, Pays v (fun i => v i h) D j (value v j (O j)))
    (source : Source v O t) (bare : x ∉ C) (exposed : x ∈ W p)
    (nonempty : D.Nonempty) (hk : h ∈ K)
    (core : ∀ j, W j ⊆ C → j = t ∨ W j = D ∨ W j = K) :
    (∃ i, O i = {x} ∧ ¬ Home v O p i) ∧ v p x < max (v p h) (value v p D) := by
  classical
  obtain ⟨S,R⟩ := search (Y:=fun _ => True) arena trivial s.no
  obtain ⟨i,hi,oi⟩ := named s.paid R.start exposed bare
  have closed := close_old (C:=C) (O:=O) R s.nn (fun j _ => basic j)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
  obtain ⟨large,back⟩ := split s R.start (fun i _ j _ => arena.uniq i j)
    (nonempty_iff_ne_empty.mp ⟨i,hi⟩) closed
  let T := S.filter fun j => W j ⊆ C
  have atmost : (T.erase t).card ≤ 1 := by
    have opposed (j k : I) (hj : j ∈ S) (hk' : k ∈ S) (dj : W j = D)
        (kk : W k = K) : False := by
      have le := atom_le s.nn p (show h ∈ W k by rw [kk]; exact hk)
      rcases le_total (value v p (W k)) (value v p D) with lt|lt
      · exact (lift R s.nn trivial hj
          (by rw [dj]; exact ⟨le.trans lt,self_heads s.nn _ _⟩)).2 rfl
      exact (lift R s.nn trivial hk'
        ⟨le,fun x hx => (self_heads s.nn p _ x hx).trans lt⟩).2 rfl
    have pick (j : I) (hj : j ∈ T.erase t) : j ∈ S ∧ (W j = D ∨ W j = K) := by
      obtain ⟨jt,ht⟩ := mem_erase.mp hj
      obtain ⟨js,jc⟩ := mem_filter.mp ht
      exact ⟨js,(core j jc).resolve_left jt⟩
    apply card_le_one.mpr
    intro j hj k ht
    obtain ⟨js,dj|kj⟩ := pick j hj <;> obtain ⟨ks,dk|kk⟩ := pick k ht
    · obtain ⟨d,hd⟩ := nonempty
      exact arena.uniq _ _ d (by rwa [dj]) (by rwa [dk])
    · exact (opposed j k js ks dj kk).elim
    · exact (opposed k j ks js dk kj).elim
    exact arena.uniq _ _ h (by rwa [kj]) (by rwa [kk])
  have tt : t ∈ T := by
    by_contra miss
    rw [erase_eq_of_notMem miss] at atmost
    exact (by change 2 ≤ T.card at large; omega)
  rw [card_erase_of_mem tt] at atmost
  refine ⟨⟨i,oi,back (by change T.card ≤ 2;omega) (mem_filter.mp tt).1 source i hi⟩,?_⟩
  by_contra! le
  obtain ⟨hp,jp⟩ := max_le_iff.mp le
  have xp := atom_le s.nn p exposed
  exact (lift R s.nn trivial R.start
    ⟨hp.trans xp,fun z hz => (self_heads s.nn p _ z hz).trans (jp.trans xp)⟩).2 rfl

end Wake
#print axioms Wake.boundary
end
end EFXNPlusFive.CommonTopMenu

