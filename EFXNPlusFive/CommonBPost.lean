import EFXNPlusFive.CommonConeMenu
import EFXNPlusFive.CommonFirst

/-! Detached exterior assignments. A permutation keeps the three centres
fixed; prices and physical coverage are checked *after* their new awards.
Coverage plus the exact five-unit surplus precludes any repeated atom. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


structure Swing (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  fp : σ p = p
  ft : σ t = t
  fm : σ m = m
  gain : ∀ i, i ∉ ({p,t,m} : Finset I) → value v i (O i) ≤ value v i (A (σ i))

namespace Swing

abbrev receipt (A : I → Finset G) (p t m : I) (σ : Equiv.Perm I)
    (P T M : Finset G) (i : I) : Finset G := board A p t m P T M (σ i)

abbrev Bill (v : I → G → ℝ) (A : I → Finset G) (p t m : I) (σ : Equiv.Perm I)
    (P T M : Finset G) (i : I) : ℝ := value v i (receipt A p t m σ P T M i)

omit [Fintype G] [Fintype I] [DecidableEq G] in
theorem other (f : Swing v O p t m A σ) (hi : i ∉ ({p,t,m} : Finset I)) :
    σ i ∉ ({p,t,m} : Finset I) := by
  simp only [mem_insert,mem_singleton,not_or] at *
  exact ⟨fun h' => hi.1 (σ.injective (h'.trans f.fp.symm)),
    fun h' => hi.2.1 (σ.injective (h'.trans f.ft.symm)),
    fun h' => hi.2.2 (σ.injective (h'.trans f.fm.symm))⟩

omit [Fintype G] [Fintype I] [DecidableEq G] in
theorem off (f : Swing v O p t m A σ) (hi : i ∉ ({p,t,m} : Finset I)) :
    receipt A p t m σ P T M i = A (σ i) := by
  have h' := f.other hi
  simp only [mem_insert,mem_singleton,not_or] at h'
  simp [receipt,board,h'.1,h'.2.1,h'.2.2]

omit [Fintype G] [Fintype I] [DecidableEq G] in
theorem bills (f : Swing v O p t m A σ) (base : PaidThree v C {p,t,m} O)
    {test : I → ℝ → Prop}
    (hp : test p (value v p P)) (ht : test t (value v t T)) (hm : test m (value v m M))
    (rest : ∀ i, i ∉ ({p,t,m} : Finset I) → test i (value v i (A (σ i)))) :
    ∀ i, test i (Bill v A p t m σ P T M i) := by
  obtain ⟨pt,pm,tm⟩ := distinct base
  intro i
  by_cases hi : i ∈ ({p,t,m} : Finset I)
  · simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · simpa [Bill,receipt,board,f.fp] using hp
    · simpa [Bill,receipt,board,f.ft,pt.symm] using ht
    · simpa [Bill,receipt,board,f.fm,pm.symm,tm.symm] using hm
  rw [Bill,f.off hi]
  exact rest i hi

omit [DecidableEq I] in
theorem counted (cover : ∀ x, ∃ i, x ∈ A i)
    (small : ∑ i, (A i).card ≤ Fintype.card G) :
    ∀ i j x, x ∈ A i → x ∈ A j → i = j := by
  classical
  intro i j x hi hj
  by_contra ij
  let B (k : I) := if k = i then (A i).erase x else A k
  have full : univ ⊆ univ.biUnion B := by
    intro y _
    obtain ⟨k,hk⟩ := cover y
    apply mem_biUnion.mpr
    by_cases ki : k = i
    · by_cases yx : y = x
      · exact ⟨j,mem_univ _,by simpa [B,Ne.symm ij,yx] using hj⟩
      subst k
      exact ⟨i,mem_univ _,by simp [B,yx,hk]⟩
    exact ⟨k,mem_univ _,by simpa [B,ki] using hk⟩
  have lt : ∑ k, (B k).card < ∑ k, (A k).card := by
    apply sum_lt_sum
    · intro k _
      by_cases ki : k = i
      · subst k; simpa [B] using card_le_card (erase_subset x (A i))
      simp [B,ki]
    exact ⟨i,mem_univ _,by simpa [B] using card_erase_lt_of_mem hi⟩
  have h := (card_le_card full).trans card_biUnion_le
  rw [card_univ] at h
  exact not_lt_of_ge (small.trans h) lt

theorem complete {R : Finset I} (S : Trial v C rank {p,t,m} O)
    (sub : ({p,t,m} : Finset I) ⊆ R)
    (off : ∀ i ∉ R, A i = O i)
    (cover : ∀ x, x ∈ C ∨ (∃ i ∈ R, x ∈ O i) → ∃ i ∈ R, x ∈ A i)
    (small : ∑ i ∈ R, (A i).card ≤ R.card + 5) (σ : Equiv.Perm I)
    (pay : ∀ i, ∀ j ∈ R, Heads v i (A j) (value v i (A (σ i)))) : False := by
  have full (x : G) : ∃ i, x ∈ A i := by
    by_cases xc : x ∈ C
    · obtain ⟨i,_,hi⟩ := cover x (.inl xc)
      exact ⟨i,hi⟩
    obtain ⟨i,hi⟩ := S.paid.outside x xc
    by_cases h : i ∈ R
    · obtain ⟨j,_,hj⟩ := cover x (.inr ⟨i,h,hi⟩)
      exact ⟨j,hj⟩
    exact ⟨i,by rwa [off _ h]⟩
  have bare (i : I) (hi : i ∉ R) : ∃ y, A i = {y} := by
    obtain ⟨y,_,eq⟩ := S.paid.bare i (fun h => hi (sub h))
    exact ⟨y,(off _ hi).trans eq⟩
  have mass : ∑ i, (A i).card ≤ Fintype.card G := by
    have count : ∑ i ∈ univ \ R, (A i).card = (univ \ R).card := by
      rw [sum_eq_card_nsmul (b := 1)]
      · simp
      intro i hi
      obtain ⟨_,eq⟩ := bare i (mem_sdiff.mp hi).2
      rw [eq,card_singleton]
    have all := card_sdiff_add_card_eq_card (subset_univ R)
    rw [card_univ] at all
    rw [← sum_sdiff (subset_univ R),count,S.hex]
    omega
  apply S.no
  apply exists_efx_of_bundles v (A ∘ σ)
  · intro x
    obtain ⟨i,hi⟩ := full x
    exact ⟨σ.symm i,by simpa using hi⟩
  · exact fun _ _ x hi hj => σ.injective (counted full mass _ _ x hi hj)
  intro i j
  change Heads v i (A (σ j)) (value v i (A (σ i)))
  by_cases hj : σ j ∈ R
  · exact pay i _ hj
  obtain ⟨y,eq⟩ := bare _ hj
  rw [eq]
  exact bare_heads (sum_nonneg fun x _ => S.nn i x)


theorem close4 (S : Trial v C rank {p,t,m} O)
    (hr : r ∉ ({p,t,m} : Finset I)) (or' : O r = {x})
    (cov : ∀ a ∈ insert x C, a ∈ P ∨ a ∈ T ∨ a ∈ M ∨ a ∈ J)
    (small : P.card + T.card + M.card + J.card ≤ 9)
    (σ : Equiv.Perm I)
    (pay : ∀ i, let w := Bill v (swapIn O r J) p t m σ P T M i
                Heads v i P w ∧ Heads v i T w ∧ Heads v i M w ∧ Heads v i J w) : False := by
  let Q := board (swapIn O r J) p t m P T M
  obtain ⟨pth,pm,tm⟩ := distinct S.paid
  simp only [mem_insert,mem_singleton,not_or] at hr
  obtain ⟨rp,rt,rm⟩ := hr
  have p1 : Q p = P := by simp [Q,board]
  have t1 : Q t = T := by simp [Q,board,pth.symm]
  have m1 : Q m = M := by simp [Q,board,pm.symm,tm.symm]
  have r1 : Q r = J := by simp [Q,board,swapIn,rp,rt,rm]
  apply complete (R:={p,t,m,r}) (A:=Q) S (by simp [insert_subset]) _ _ _ σ
  · intro i j hj
    have all := pay i
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · rw [p1];exact all.1
    · rw [t1];exact all.2.1
    · rw [m1];exact all.2.2.1
    · rw [r1];exact all.2.2.2
  · intro i hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    obtain ⟨np,nt,nm,nr⟩ := hi
    simp [Q,board,swapIn,np,nt,nm,nr]
  · intro a ha
    have h : a ∈ insert x C := by
      rcases ha with hc|⟨i,hi,ha⟩
      · simp [hc]
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · have hc := (S.paid.active i (by simp)).2 ha; simp [hc]
      · have hc := (S.paid.active i (by simp)).2 ha; simp [hc]
      · have hc := (S.paid.active i (by simp)).2 ha; simp [hc]
      · rw [or',mem_singleton] at ha; simp [ha]
    simpa [exists_mem_insert,p1,t1,m1,r1] using cov a h
  · simp [sum_insert,card_insert_of_notMem,p1,t1,m1,r1,pth,pm,tm,Ne.symm rp,Ne.symm rt,Ne.symm rm]
    omega

theorem close5 (S : Trial v C rank {p,t,m} O)
    (hr : r ∉ ({p,t,m} : Finset I)) (or' : O r = {x})
    (hs : s ∉ ({p,t,m} : Finset I)) (sr : s ≠ r) (os : O s = {y})
    (cov : ∀ a ∈ insert y (insert x C), a ∈ P ∨ a ∈ T ∨ a ∈ M ∨ a ∈ J ∨ a ∈ K)
    (small : P.card + T.card + M.card + J.card + K.card ≤ 10)
    (σ : Equiv.Perm I)
    (pay : ∀ i, let w := Bill v (swapIn (swapIn O r J) s K) p t m σ P T M i
                Heads v i P w ∧ Heads v i T w ∧ Heads v i M w ∧ Heads v i J w ∧ Heads v i K w) : False := by
  let Q := board (swapIn (swapIn O r J) s K) p t m P T M
  obtain ⟨pth,pm,tm⟩ := distinct S.paid
  simp only [mem_insert,mem_singleton,not_or] at hr hs
  obtain ⟨rp,rt,rm⟩ := hr
  obtain ⟨sp,st,sm⟩ := hs
  have p1 : Q p = P := by simp [Q,board]
  have t1 : Q t = T := by simp [Q,board,pth.symm]
  have m1 : Q m = M := by simp [Q,board,pm.symm,tm.symm]
  have r1 : Q r = J := by simp [Q,board,swapIn,rp,rt,rm,sr.symm]
  have s1 : Q s = K := by simp [Q,board,swapIn,sp,st,sm]
  apply complete (R:={p,t,m,r,s}) (A:=Q) S (by simp [insert_subset]) _ _ _ σ
  · intro i j hj
    have all := pay i
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · rw [p1];exact all.1
    · rw [t1];exact all.2.1
    · rw [m1];exact all.2.2.1
    · rw [r1];exact all.2.2.2.1
    · rw [s1];exact all.2.2.2.2
  · intro i hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    obtain ⟨np,nt,nm,nr,ns⟩ := hi
    simp [Q,board,swapIn,np,nt,nm,nr,ns]
  · intro a ha
    have h : a ∈ insert y (insert x C) := by
      rcases ha with hc|⟨i,hi,ha⟩
      · simp [hc]
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · have hc := (S.paid.active i (by simp)).2 ha; simp [hc]
      · have hc := (S.paid.active i (by simp)).2 ha; simp [hc]
      · have hc := (S.paid.active i (by simp)).2 ha; simp [hc]
      · rw [or',mem_singleton] at ha; simp [ha]
      · rw [os,mem_singleton] at ha; simp [ha]
    simpa [exists_mem_insert,p1,t1,m1,r1,s1] using cov a h
  · simp [sum_insert,card_insert_of_notMem,p1,t1,m1,r1,s1,pth,pm,tm,Ne.symm rp,Ne.symm rt,Ne.symm rm,Ne.symm sp,Ne.symm st,Ne.symm sm,sr.symm]
    omega
#print axioms close4
#print axioms close5
end Swing
end
end EFXNPlusFive.CommonTopMenu

