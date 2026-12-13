import EFXNPlusFive.CommonBExit
import EFXNPlusFive.CommonSwapTable
import EFXNPlusFive.CommonFirst
import EFXNPlusFive.CommonPlainBank
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l n o : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d α β γ δ θ : G} {Y : Finset I}


namespace SmallArms

/-- We can certify a four-pair ending by local physical facts. The exact
five-good surplus forces both the number of pairs and the seating of every
exterior atom; neither is a hypothesis on the ending. -/
def Slot (C P : Finset G) := (P.card = 2 ∧ P ⊆ C) ∨ ∃ x ∉ C, P = {x}

theorem count_slots (s : Finset I) {n : ℕ} (size : ∀ i ∈ s, (A i).card = n)
    (uniq : ∀ i j x, x ∈ A i → x ∈ A j → i = j) :
    (s.biUnion A).card = s.card * n := by
  have dis : (s : Set I).PairwiseDisjoint A :=
    fun i _ j _ ne => disjoint_left.mpr (fun x hx hy => ne (uniq i j x hx hy))
  rw [card_biUnion dis,sum_const_nat size]

theorem eight (s : Trial v C rank {p,t,m} O) : C.card = 8 := by
  let R : Finset I := univ \ {p,t,m}
  have eq : R.biUnion O = univ \ C := by
    ext x
    rw [mem_biUnion,mem_sdiff]
    constructor
    · rintro ⟨i,hi,hx⟩
      exact ⟨mem_univ _,fun hc => (mem_sdiff.mp hi).2 (((deck s.paid).where_active i hx).mp hc)⟩
    rintro ⟨_,hc⟩
    obtain ⟨i,hi⟩ := s.paid.outside x hc
    exact ⟨i,mem_sdiff.mpr ⟨mem_univ _,fun act => hc (((deck s.paid).where_active i hi).mpr act)⟩,hi⟩
  have size (i : I) (hi : i ∈ R) : (O i).card = 1 := by
    obtain ⟨q,_,e⟩ := s.paid.bare _ (mem_sdiff.mp hi).2
    rw [e,card_singleton]
  have n := count_slots R size s.paid.unique
  rw [eq,mul_one] at n
  have id := card_sdiff_add_card_eq_card (subset_univ ({p,t,m} : Finset I))
  have gd := card_sdiff_add_card_eq_card (subset_univ C)
  rw [s.paid.three,card_univ] at id
  rw [card_univ,s.hex,n] at gd
  change R.card + 3 = _ at id
  omega

theorem close_slots (s : Trial v C rank {p,t,m} O) (zc : z ∉ C)
    (shape : ∀ i, Slot (insert z C) (A i))
    (uniq : ∀ i j x, x ∈ A i → x ∈ A j → i = j)
    (pay : ∀ i x, x ∈ insert z C → v i x ≤ value v i (A i)) : False := by
  let D := insert z C
  let P := univ.filter (fun i => (A i).card = 2)
  let R := univ \ P
  have pair (i) (hi : i ∈ P) : (A i).card = 2 ∧ A i ⊆ D := by
    rcases shape i with ready|⟨x,_,eq⟩
    · exact ready
    have two := (mem_filter.mp hi).2
    simp [eq] at two
  have bare (i) (hi : i ∉ P) : ∃ q ∉ D, A i = {q} :=
    (shape i).resolve_left (fun two => hi (mem_filter.mpr ⟨mem_univ _,two.1⟩))
  have bound : P.biUnion A ⊆ D := by
    intro x hx
    obtain ⟨i,hi,q⟩ := mem_biUnion.mp hx
    exact (pair i hi).2 q
  have low : R.biUnion A ⊆ univ \ D := by
    intro x hx
    obtain ⟨i,hi,q⟩ := mem_biUnion.mp hx
    obtain ⟨r,rc,e⟩ := bare _ (mem_sdiff.mp hi).2
    rw [e,mem_singleton] at q
    exact mem_sdiff.mpr ⟨mem_univ _,q.symm ▸ rc⟩
  have size (i) (hi : i ∈ R) : (A i).card = 1 := by
    obtain ⟨q,_,e⟩ := bare _ (mem_sdiff.mp hi).2
    rw [e,card_singleton]
  have h9 : D.card = 9 := by rw [show D = insert z C from rfl,card_insert_of_notMem zc,eight s]
  have high := card_le_card bound
  rw [count_slots P (fun i hi => (pair i hi).1) uniq,h9] at high
  have n := count_slots R size uniq
  rw [mul_one] at n
  have lower := card_le_card low
  have id := card_sdiff_add_card_eq_card (subset_univ P)
  have gd := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ] at id
  rw [card_univ,s.hex,h9] at gd
  change R.card + P.card = _ at id
  have all := eq_of_subset_of_card_le low (by omega)
  apply s.no4
  refine ⟨D,P,A,by omega,pair,bare,?_,uniq,pay⟩
  intro x hc
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp
    (show x ∈ R.biUnion A from all.symm ▸ mem_sdiff.mpr ⟨mem_univ _,hc⟩)
  exact ⟨i,hi⟩

/-- All rows except the three named centres have been physically seated,
avoiding the remaining reserve F. -/
structure Panel (v : I → G → ℝ) (O : I → Finset G) (C F : Finset G)
    (p t m : I) (A : I → Finset G) : Prop where
  gain : ∀ i, i ∉ ({p,t,m} : Finset I) → value v i (O i) ≤ value v i (A i)
  slot : ∀ i, i ∉ ({p,t,m} : Finset I) → Slot C (A i)
  unique : ∀ i j, i ∉ ({p,t,m} : Finset I) → j ∉ ({p,t,m} : Finset I) →
    ∀ x ∈ A i, x ∈ A j → i = j
  free : ∀ i, i ∉ ({p,t,m} : Finset I) → ∀ x ∈ A i, x ∉ F

theorem initial (s : PaidThree v C {p,t,m} O) :
    Panel v O C C p t m O := by
  refine ⟨fun _ _ => le_rfl,fun _ hi => Or.inr (s.bare _ hi),fun i j _ _ => s.unique i j,?_⟩
  intro i hi x hx yes
  exact hi (((deck s).where_active i hx).mp yes)


structure Seat (v : I → G → ℝ) (C F : Finset G) (h z : G) (i : I) (P : Finset G) : Prop where
  shape : Slot (insert z C) P
  reserve : P ⊆ F
  high : v i h ≤ value v i P
  pad : v i z ≤ value v i P

theorem Panel.close (L : Panel v O C F p t m A)
    (s : Trial v C rank {p,t,m} O) (hh : Highest v C h) (zc : z ∉ C) (zf : z ∈ F)
    (cost : ∀ i, i ∉ ({p,t,m} : Finset I) → v i z ≤ value v i (O i))
    (sp : Seat v C F h z p P) (st : Seat v C F h z t Q) (sm : Seat v C F h z m J)
    (pq : Disjoint P Q) (pj : Disjoint P J) (qj : Disjoint Q J) : False := by
  let M : Finset I := {p,t,m}
  let B := board A p t m P Q J
  obtain ⟨pt,pm,tm⟩ := distinct s.paid
  have bp : B p = P := by simp [B,board]
  have bt : B t = Q := by simp [B,board,pt.symm]
  have bm : B m = J := by simp [B,board,pm.symm,tm.symm]
  have centres (i : I) (hi : i ∈ M) : Seat v C F h z i (B i) := by
    simp only [M,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · rwa [bp]
    · rwa [bt]
    rwa [bm]
  have aside (i : I) (hi : i ∉ M) : B i = A i := by
    simp only [M,mem_insert,mem_singleton,not_or] at hi
    simp [B,board,hi.1,hi.2.1,hi.2.2]
  have ext (i : I) (hi : i ∉ M) (x : G) (hx : x ∈ B i) : x ∉ F :=
    L.free i hi x ((aside i hi) ▸ hx)
  have centre_sep (i j : I) (hi : i ∈ M) (hj : j ∈ M) (ne : i ≠ j) :
      Disjoint (B i) (B j) := by
    simp only [M,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | (simp only [bp,bt,bm];first | assumption | exact pq.symm | exact pj.symm | exact qj.symm)
  apply close_slots s zc (A:=B)
  · intro i
    by_cases hi : i ∈ M
    · exact (centres i hi).shape
    rw [aside i hi]
    rcases L.slot i hi with ⟨sz,sub⟩|⟨x,xc,eq⟩
    · exact Or.inl ⟨sz,sub.trans (subset_insert _ _)⟩
    have xz : x ≠ z := fun e => L.free i hi x (by simp [eq]) (e.symm ▸ zf)
    exact Or.inr ⟨x,by simp [xz,xc],eq⟩
  · intro i j x hx hy
    by_cases hi : i ∈ M <;> by_cases hj : j ∈ M
    · exact by_contra fun ne => disjoint_left.mp (centre_sep i j hi hj ne) hx hy
    · exact (ext j hj x hy ((centres i hi).reserve hx)).elim
    · exact (ext i hi x hx ((centres j hj).reserve hy)).elim
    exact L.unique i j hi hj _ ((aside i hi) ▸ hx) ((aside j hj) ▸ hy)
  intro i x hx
  by_cases hi : i ∈ M
  · rcases mem_insert.mp hx with rfl|core
    · exact (centres i hi).pad
    exact (hh.best _ _ core).trans (centres i hi).high
  rw [aside i hi]
  apply le_trans _ (L.gain i hi)
  rcases mem_insert.mp hx with rfl|core
  · exact cost i hi
  exact s.paid.paid i x core

end SmallArms
#print axioms SmallArms.Panel.close
end EFXNPlusFive.CommonTopMenu
