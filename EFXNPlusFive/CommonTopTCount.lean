import EFXNPlusFive.CommonTopTSide

/-! Exact physical inventory and the two reached tickets when a bare label is released. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B N : I → Finset G} {Q J Y : Finset G} {q y w c d l : G} {s : I}
variable {d₀ d₁ : I} {X : Finset I}

open EFXNPlusFive.CommonReach
variable {R U V W : Finset G}

variable {K : Finset G}

namespace Swing
variable {M : Finset G}
theorem unique_on {R : Finset I} (S : Trial v C rank {p,t,m} O)
    (sub : ({p,t,m} : Finset I) ⊆ R)
    (off : ∀ i ∉ R, A i = O i)
    (cover : ∀ x, x ∈ C ∨ (∃ i ∈ R, x ∈ O i) → ∃ i ∈ R, x ∈ A i)
    (small : ∑ i ∈ R, (A i).card ≤ R.card + 5) :
    ∀ i j x, x ∈ A i → x ∈ A j → i = j := by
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
  exact counted full mass

theorem unique4 (S : Trial v C rank {p,t,m} O)
    (hr : r ∉ ({p,t,m} : Finset I)) (or' : O r = {x})
    (cov : ∀ a ∈ insert x C, a ∈ P ∨ a ∈ T ∨ a ∈ M ∨ a ∈ J)
    (small : P.card + T.card + M.card + J.card ≤ 9)
    : ∀ i j x, x ∈ board (swapIn O r J) p t m P T M i →
        x ∈ board (swapIn O r J) p t m P T M j → i = j := by
  let Q := board (swapIn O r J) p t m P T M
  obtain ⟨pth,pm,tm⟩ := distinct S.paid
  simp only [mem_insert,mem_singleton,not_or] at hr
  obtain ⟨rp,rt,rm⟩ := hr
  have p1 : Q p = P := by simp [Q,board]
  have t1 : Q t = T := by simp [Q,board,pth.symm]
  have m1 : Q m = M := by simp [Q,board,pm.symm,tm.symm]
  have r1 : Q r = J := by simp [Q,board,swapIn,rp,rt,rm]
  apply unique_on (R:={p,t,m,r}) (A:=Q) S (by simp [insert_subset])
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

end Swing

namespace TMarket
variable (S : TMarket v C rank O p t m h u g a b ρ)
include S

theorem count (xt : x ∈ O t) (zs : TOnly v O p t m s) (old : O s = {z}) (zc : z ∉ C)
    (mz : z ∈ A m)
    (unique : ∀ i j y, y ∈ A i → y ∈ A j → i = j)
    (stock : ∀ i, TOnly v O p t m i →
      A i = {h,g} ∨ A i = insert b ((O t).erase x) ∨
        ∃ j y, TOnly v O p t m j ∧ O j = {y} ∧ y ∉ C ∧ A i = {y})
    (pay : ∀ i, i ≠ m → Can v h (insert b ((O t).erase x)) A m i i)
    (no : ∀ δ : Equiv.Perm I, (∀ i, Can v h (insert b ((O t).erase x)) A m i (δ i)) → False) :
    False := by
  let Z := TOnly v O p t m
  let F := fun i => i = m ∨ Z i
  let D := insert b ((O t).erase x)
  obtain ⟨X,reach⟩ := CommonReach.create (Can v h D A m) F m (.inl rfl) pay no
  have inside (i) (ix : i ∈ X) (im : i ≠ m) : Z i := (reach.region i ix).resolve_left im
  have cmp : ScopedComparison v h C D A m F X Z O := by
    refine ⟨S.trial.nn,reach,fun i _ j _ => unique i j,fun _ => Or.inr,inside,?_,
      fun i _ => S.paid.paid i h S.h_core,.inl (fun i _ => S.low_triple_guard xt S.bank i)⟩
    intro j jx out
    by_cases jm : j = m
    · exact ⟨s,z,zs,by rw [jm];exact mz,zc,old⟩
    rcases stock j (inside j jx jm) with eq|eq|⟨k,y,kz,ky,yc,jy⟩
    · exact (out (by rw [eq]; exact insert_subset S.h_core (singleton_subset_iff.mpr S.spare.mem))).elim
    · exact (out (by rw [eq]; exact insert_subset ((S.paid.active p (by simp)).2 S.bp) (Subset.trans (erase_subset ..) (S.paid.active t (by simp)).2))).elim
    exact ⟨k,y,kz,by simp [jy],yc,ky⟩
  have two : Two A C X := by
    by_contra small
    have clr : Clear (OnSide Z (Arc v O)) := by
      intro E ne
      obtain ⟨i,hi,src⟩ := S.trial.clear E ne
      exact ⟨i,hi,fun j hj e => src j hj e.2.2⟩
    obtain ⟨i,zi,src,_,_,_,_,yc,oy⟩ := cmp.bare_source small
      ⟨s,cmp.representative zs reach.start mz old⟩ clr
    exact S.t_only_not_bare zi yc oy src
  have core (j) (jx : j ∈ X) (jc : A j ⊆ C) : A j = {h,g} ∨ A j = D := by
    have jm : j ≠ m := fun eq => zc (jc (by rw [eq];exact mz))
    rcases stock j (inside j jx jm) with eq|eq|⟨_,y,_,_,yc,jy⟩
    · exact .inl eq
    · exact .inr eq
    exact (yc (jc (by simp [jy]))).elim
  have endgame (i j) (ix : i ∈ X) (jx : j ∈ X) (ih : A i = {h,g}) (jd : A j = D) : False :=
    (reach.pull S.trial.nn (.inl rfl) ix
      (atom_le S.trial.nn m (by simp [ih])) (.inr ⟨j,jx,jd⟩)).2 rfl
  obtain ⟨i,ix,j,jx,ij,ic,jc⟩ := two
  rcases core i ix ic with ih|id <;> rcases core j jx jc with jh|jd
  · exact ij (unique i j h (by simp [ih]) (by simp [jh]))
  · exact endgame i j ix jx ih jd
  · exact endgame j i jx ix jh id
  exact ij (unique i j b (by simp [id,D]) (by simp [jd,D]))

end TMarket
#print axioms TMarket.count
#print axioms Swing.unique4
end
end EFXNPlusFive.CommonTopMenu
