import EFXNPlusFive.CommonSwapSmall

/-!
# Open an occupied slot while seating the second centre

The old receipt map is used only off the two current centres. Seating z
at m and opening r transfers exactly the old packet at r into the free
inventory. Either the distinguished triple or the mixed pair may move.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

theorem change_hole {L : I → ℝ} (rack : Rack v L D p m (insert z P) V)
    (hr : Other p m r) (fresh : z ∉ P)
    (mz : Pays v L D m (v m z)) :
    ∃ A, Rack v L D p r (P ∪ V r) A ∧ A m = {z} ∧ ∀ i, i ≠ m → A i = V i := by
  let A := Function.update V m ({z} : Finset G)
  have atM : A m = {z} := Function.update_self ..
  have stays (i) (hi : i ≠ m) : A i = V i := Function.update_of_ne hi _ _
  have zn (i : I) (hi : Other p m i) : z ∉ V i :=
    fun he => rack.free i hi _ he (mem_insert_self _ _)
  refine ⟨A,⟨hr.1.symm,?_,?_,?_,?_,?_⟩,atM,stays⟩
  · intro c hc
    by_cases eq : c = z
    · exact ⟨m,⟨rack.sep.symm,hr.2.symm⟩,by rw [atM,eq];simp⟩
    obtain ⟨i,hi,yes⟩ := rack.cover c (by
      intro he
      exact hc (mem_union_left _ ((mem_insert.mp he).resolve_left eq)))
    exact ⟨i,⟨hi.1,fun e' => hc (mem_union_right _ (e' ▸ yes))⟩,by rwa [stays i hi.2]⟩
  · intro i hi c hc hu
    by_cases im : i = m
    · rw [im,atM] at hc
      rw [mem_singleton.mp hc] at hu
      exact (mem_union.mp hu).elim fresh (zn _ hr)
    have io : Other p m i := ⟨hi.1,im⟩
    rw [stays _ im] at hc
    exact (mem_union.mp hu).elim (fun h' => rack.free i io c hc (mem_insert_of_mem h'))
      (fun h' => hi.2 (rack.uniq i r io hr _ hc h'))
  · intro i j hi hj c hc hd
    by_cases im : i = m
    · by_cases jm : j = m
      · exact im.trans jm.symm
      rw [im,atM] at hc
      rw [stays _ jm,mem_singleton.mp hc] at hd
      exact (zn _ ⟨hj.1,jm⟩ hd).elim
    rw [stays _ im] at hc
    by_cases jm : j = m
    · rw [jm,atM] at hd
      rw [mem_singleton.mp hd] at hc
      exact (zn _ ⟨hi.1,im⟩ hc).elim
    rw [stays _ jm] at hd
    exact rack.uniq i j ⟨hi.1,im⟩ ⟨hj.1,jm⟩ c hc hd
  · intro i hi
    by_cases im : i = m
    · exact .inr (.inl ⟨z,by rw [im,atM]⟩)
    rw [stays _ im]
    exact rack.shape i ⟨hi.1,im⟩
  intro i hi
  by_cases im : i = m
  · rw [im,atM,value,sum_singleton]; exact mz
  rw [stays _ im]
  exact rack.paid i ⟨hi.1,im⟩

namespace SwapTable
variable (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
include s

theorem offer (rack : Rack v (fun i => v i h) {b,g,x} p m (insert w (insert z {h,y})) V)
    (path : SwapPath v V p m r k σ {h,y})
    (pays : ∀ i, Other p m i → Heads v i (insert w (V r)) (value v i (V i)))
    (atM : Heads v m (insert w (V r)) (v m z)) : False := by
  have nn := s.trial.nn
  have hp : v p h ≤ value v p {h,y} := atom_le nn _ (by simp)
  have high {i : I} {l : ℝ} (h' : v i h ≤ l) :=
    pair_heads nn h' ((s.highest.best i _ s.yc).trans h')
  have apart (c : G) (hc : c ∈ V r) : c ∉ insert w (insert z {h,y}) :=
    rack.free r path.src _ hc
  have disj (c : G) (hc : c ∈ ({h,y} : Finset G)) : c ∉ insert w (V r) := by
    intro yes
    rcases mem_insert.mp yes with eq|other
    · exact s.rev.six.skip.1 (mem_insert_of_mem (eq ▸ hc))
    exact apart _ other (mem_insert_of_mem (mem_insert_of_mem hc))
  have hz : z ∉ insert w ({h,y} : Finset G) := by
    simp [s.zn s.wc,s.zn s.highest.label,s.zn s.yc]
  have zv : z ∉ V r := fun e' => apart _ e' (by simp)
  apply s.trial.no
  rcases le_total (value v p (insert w (V r))) (value v p {h,y}) with prefer|prefer
  · have rr : Rack v (fun i => v i h) {b,g,x} p m (insert z (insert w {h,y})) V := by
      rw [insert_comm z w]; exact rack
    obtain ⟨A,new,az,fixed⟩ := change_hole rr path.src hz s.mz
    have up : value v r (V r) ≤ value v r (insert w (V r)) :=
      mono_value nn r (subset_insert _ _)
    refine new.finish nn {h,y} (insert w (V r)) ?_ disj
      ⟨hp,Heads.raise s.cheap hp⟩ ((rack.paid _ path.src).mono up)
      (heads_of_ge nn prefer) (high (((rack.paid _ path.src).mono up).1)) ?_
    · intro c; simp only [mem_union,mem_insert,mem_singleton]; tauto
    intro i hi
    refine ⟨high (new.paid i hi).1,?_⟩
    by_cases im : i = m
    · rw [im,az,value,sum_singleton];exact atM
    rw [fixed _ im]
    exact pays i ⟨hi.1,im⟩
  have new := rack.deliver (F' := insert z (insert w (V r))) path.src path.grant
    (by intro c;simp only [mem_insert,mem_singleton];tauto)
    (by
      intro c hc eq
      exact (mem_insert.mp eq).elim (fun e' => hz (mem_insert_of_mem (e' ▸ hc))) (disj _ hc))
    (.inr (.inr ⟨h,y,rfl,fun _ => le_rfl,fun i => s.highest.best i _ s.yc⟩))
  have up := hp.trans prefer
  refine new.finish nn (insert w (V r)) {z}
    (by intro c;simp only [mem_insert,mem_singleton];tauto) ?_
    ⟨up,Heads.raise s.cheap up⟩ (by rw [value,sum_singleton];exact s.mz)
    (bare_heads ((nn p h).trans up)) (by rw [value,sum_singleton];exact atM) ?_
  · intro c hc hz'
    rw [mem_singleton.mp hz'] at hc
    exact (mem_insert.mp hc).elim (s.zn s.wc) zv
  intro i hi
  exact ⟨Heads.raise (pays i hi) (path.grant.gain _ hi),
    bare_heads ((nn i h).trans (new.paid i hi).1)⟩

#print axioms offer

end SwapTable
end EFXNPlusFive.CommonTopMenu
