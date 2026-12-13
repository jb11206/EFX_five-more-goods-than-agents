import EFXNPlusFive.FreePairPress
import EFXNPlusFive.FreeFreightChoice

/-! Exactly one inner vacancy and a reserved pair, at an arbitrary
pointwise bill. Only the occupied rows receive a bill. -/
namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [DecidableEq I] {v : I → G → ℝ}
    {C T S J Q K : Finset G} {s t p : I} {X P : Finset I} {N H : I → Finset G}
    {pay price : I → Finset G → Prop}

def Berth (X : Finset I) (T : Finset G) (t : I) (Q : Finset G)
    (pay : I → Finset G → Prop) : Prop :=
  t ∈ X ∧ ∃ p ∈ X.erase t, ∃ H, Seats H ((X.erase t).erase p) T ∧ pay p Q ∧
    ∀ i ∈ X, ∀ g ∈ H i, pay i {g}

theorem berth_of_seats (ht : t ∈ X) (hp : p ∈ X.erase t)
    (seats : Seats H ((X.erase t).erase p) T)
    (hq : pay p Q) (high : ∀ i ∈ (X.erase t).erase p, ∀ g ∈ H i, pay i {g}) :
    Berth X T t Q pay := by
  let Y := (X.erase t).erase p
  let V := fun i => if i ∈ Y then H i else ∅
  obtain ⟨b,inj,ok,all⟩ := seats
  refine ⟨ht,p,hp,V,⟨b,inj,?_,all⟩,hq,?_⟩
  · intro i
    unfold V
    rw [ite_eq_left i.property]
    exact ok _
  intro i _ g hg
  by_cases hi : i ∈ Y
  · exact high _ hi _ (by simpa only [V,ite_eq_left hi] using hg)
  simp [V,hi] at hg

theorem Berth.map (a : Berth X T t Q pay)
    (h : ∀ i ∈ X, ∀ D, pay i D → price i D) :
    Berth X T t Q price := by
  obtain ⟨ht,p,hp,H,seats,hq,high⟩ := a
  exact ⟨ht,p,hp,H,seats,h _ (mem_of_mem_erase hp) _ hq,
    fun i hi g hg => h _ hi _ (high i hi g hg)⟩

theorem Berth.map_except (a : Berth X T t Q pay)
    (h : ∀ i ∈ X.erase t, ∀ D, pay i D → price i D) :
    Berth X T t Q price := by
  obtain ⟨ht,p,hp,H,seats,hq,high⟩ := a
  exact berth_of_seats ht hp seats (h _ hp _ hq)
    (fun i hi g hg => h _ (mem_of_mem_erase hi) _ (high i (mem_of_mem_erase (mem_of_mem_erase hi)) g hg))

def Total (v : I → G → ℝ) (C S J : Finset G) (i : I) (D : Finset G) : Prop :=
  Covers v C J i D ∧ ∀ k ∈ S, v i k ≤ value v i D

omit [DecidableEq I] in
theorem Covers.grow {i : I} {D : Finset G} (a : Covers v C J i D)
    (h : value v i D ≤ value v i K) : Covers v C J i K :=
  ⟨fun _ hg => (a.1 _ hg).trans h,fun _ hg => (a.2 _ hg).trans h⟩

omit [DecidableEq I] in
theorem Keeps.guards {A : I → Finset G} (a : Keeps v X N A)
    (h : ∀ i ∉ X, Covers v C J i (N i)) :
    ∀ i ∉ X, Covers v C J i (A i) :=
  fun i hi => Covers.grow (h i hi) (a _ hi)

variable [Fintype I] [Fintype G]

structure Venue (v : I → G → ℝ) (C : Finset G) (s : I) (P : Finset I)
    (N : I → Finset G) (X : Finset I) : Prop extends MenuGuard v C s P N where
  hole : s ∈ X
  reach : ∀ i ∉ X, FromPair v s P N i

theorem Shifted.venue {U : Finset G} {r e q u w α : I} {E Z : Finset I}
    {B R : I → Finset G} {d x y b l m z k : G}
    (a : Shifted v C s P N U r E B Z e p q u d x y b l m α X w R z k)
    (guard : MenuGuard v C s P N) :
    Venue v C s P N X :=
  ⟨guard,a.chamber.hole,fun i hi => ⟨q,a.other,a.follow i hi⟩⟩

omit [Fintype G] in
theorem Venue.rise {J D : Finset G} {R A : I → Finset G} (a : Venue v C s P N X)
    (generic : ∀ i, Function.Injective (value v i)) (old : Freight X S D R)
    (cur : Freight X S J A) (keep : Keeps v X N R) (rise : Keeps v X R A)
    (large : 2 ≤ J.card) (ne : D ≠ J) : Rise v s N J := by
  obtain ⟨i,hi,hJ,_⟩ := cur.owner
  exact ⟨i,fun h => hi (h.symm ▸ a.hole),lt_of_le_of_lt (keep _ hi)
    (rise.gain old generic large ne hi hJ)⟩

#print axioms Shifted.venue
#print axioms Venue.rise
end EFXNPlusFive.FreeHole
