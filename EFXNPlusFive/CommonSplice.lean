import EFXNPlusFive.CommonReprice

/-! Construct the high-search inventory by expanding the actual old
singleton slot l. The slot permutation is fixed while J is reduced. -/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P J H K : Finset G} {O F : I → Finset G}
  {h u g x y z : G} {p t m i j l : I} {σ : Equiv.Perm I}

def spliced (O : I → Finset G) (p t m l : I) (P J H : Finset G) (z x : G) : I → Finset G :=
  Function.update (board O p t m P J H) l {z,x}

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem old_pure (u : PaidThree v C {p,t,m} O) (old : O l = {z}) (zc : z ∉ C) :
    l ≠ p ∧ l ≠ t ∧ l ≠ m := by
  have off : l ∉ ({p,t,m} : Finset I) := fun yes => zc ((u.active _ yes).2 (by simp [old]))
  simpa only [mem_insert,mem_singleton,not_or] using off

omit [Fintype I] [Fintype G] in
theorem ledger_splice (u : PaidThree v C {p,t,m} O)
    (st : Stock C P K H x) (old : O l = {z}) (zc : z ∉ C) :
    Ledger (insert z C) (spliced O p t m l P K H z x) := by
  obtain ⟨lp,lt,lm⟩ := old_pure u old zc
  obtain ⟨pt,pm,tm⟩ := distinct u
  let V := board O p t m P K H
  have deck : Deck C {p,t,m} V := st.patch.deck_new u
  have active (i : I) (hi : i ∈ ({p,t,m} : Finset I)) : x ∉ V i := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with ip|it|im
    · simpa [V,board,ip] using st.left
    · simpa [V,board,it,pt.symm] using st.middle
    simpa [V,board,im,pm.symm,tm.symm] using st.right
  have fresh (i : I) : x ∉ V i := fun hx => active i ((deck.where_active _ hx).mp st.xc) hx
  have held : V l = {z} := by simp [V,board,lp,lt,lm,old]
  apply ledger_of_pad deck fresh st.xc zc held
  rcases st.final with ⟨pc,kc,hc⟩|parts
  · left
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with ip|it|im
    · simpa [V,board,ip] using pc
    · simpa [V,board,it,pt.symm] using kc
    simpa [V,board,im,pm.symm,tm.symm] using hc
  right
  intro y yx
  obtain ⟨j,hj⟩ := (board_real u parts).1 y
  refine ⟨j,?_⟩
  by_cases jt : j = t
  · simp only [board,jt,ite_eq_right pt.symm,ite_true] at hj
    simpa [V,board,jt,pt.symm] using (mem_insert.mp hj).resolve_left yx
  simpa only [V,board,ite_eq_right jt] using hj

omit [Fintype I] [Fintype G] in
theorem reserve_splice (u : PaidThree v C {p,t,m} O)
    (stock : ∀ K ⊆ J, 2 ≤ K.card → Stock C P K H x)
    (size : 2 ≤ J.card ∧ J.card ≤ 3) (pc : P.card = 2) (hc : H.card = 2)
    (old : O l = {z}) (zc : z ∉ C) (hole : σ m = l) :
    Reserve C J (spliced O p t m l P J H z x ∘ σ) m (σ.symm t) z x := by
  obtain ⟨_,lt,_⟩ := old_pure u old zc
  have pt := (distinct u).1
  have st := stock J (Subset.refl _) size.1
  refine ⟨st.xc,zc,st.patch.middle.2,size,by simp [spliced,hole],
    by simp [spliced,lt.symm,board,pt.symm],?_,?_⟩
  · intro i it
    have off : σ i ≠ t := fun e => it (σ.eq_symm_apply.mpr e)
    by_cases il : σ i = l
    · exact .inl (by simp [spliced,il])
    rw [Function.comp_apply,spliced,Function.update_of_ne il]
    by_cases ip : σ i = p
    · right;left
      simpa [board,ip] using And.intro pc st.patch.left.2
    by_cases im : σ i = m
    · right;left
      simpa [board,ip,off,im,(distinct u).2.1.symm,(distinct u).2.2.symm] using
        And.intro hc st.patch.right.2
    obtain ⟨y,_,oy⟩ := u.bare (σ i) (by simp [ip,off,im])
    exact .inr (.inr ⟨y,by simp [board,ip,off,im,oy]⟩)
  intro K sub kc
  have eq : Function.update (spliced O p t m l P J H z x ∘ σ) (σ.symm t) K =
      spliced O p t m l P K H z x ∘ σ := by
    funext i
    by_cases it : i = σ.symm t
    · simp [it,spliced,lt.symm,board,pt.symm]
    have off : σ i ≠ t := fun e => it (σ.eq_symm_apply.mpr e)
    rw [Function.update_of_ne it]
    by_cases il : σ i = l
    · simp [spliced,il]
    simp [spliced,il,board,off]
  rw [eq]
  exact (ledger_splice u (stock K sub kc) old zc).permute σ

#print axioms reserve_splice
end EFXNPlusFive.CommonHigh
