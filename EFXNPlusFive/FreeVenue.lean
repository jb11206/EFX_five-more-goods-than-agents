import EFXNPlusFive.FreeBerth

/-!
# Exterior menu rules at any actual vacancy

The primary pair and offered triples use the same exterior purities.
The vacancy and the reserved pair for the omission test may depend on
the actual offer. New triple holders improve over a genuine earlier
placement, regardless of whether exterior singleton owners have moved.
-/
namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]
    {v : I → G → ℝ} {C T S D J Q K : Finset G} {s t p : I} {X P : Finset I}
    {N R A : I → Finset G} {F : Finset (Finset G)}

namespace Venue
variable (a : Venue v C s P N X)
include a

theorem release (u : Partition C S T) (h8 : C.card = 8) (cur : Freight X S D A)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hD : D.card = 2 ∧ D ⊆ C) (hK : K.card = 4 ∧ K ⊆ C)
    (hQD : Disjoint Q D) (hQK : Disjoint Q K) (hDK : Disjoint D K)
    (inner : Berth X T t Q (Covers v C K)) (outer : ∀ i ∉ X, Covers v C K i (A i))
    (witness : ∃ i, FromPair v s P N i ∧ ∀ g ∈ C, v i g ≤ value v i K) : False := by
  obtain ⟨ht,p,hp,H,seats,pay,high⟩ := inner
  obtain ⟨E,B,b,hk,paid⟩ := cur.quartet u h8 hQ hD hK hQD hQK hDK ht hp seats
    (fun _ hi => high _ (mem_of_mem_erase (mem_of_mem_erase hi))) pay outer
  exact a.quartet b paid (by rwa [hk])

theorem swap (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i))
    (u : Partition C S T) (h8 : C.card = 8)
    (old : Freight X S D R) (cur : Freight X S J A)
    (floor : Keeps v X N R) (keep : Keeps v X R A) (riseD : Rise v s N D)
    (hD : D.card = 2 ∧ D ⊆ K)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hJ : J.card = 3 ∧ J ⊆ C) (hK : K.card = 3 ∧ K ⊆ C)
    (hQJ : Disjoint Q J) (hQK : Disjoint Q K) (hJK : Disjoint J K)
    (inner : Berth X T t Q (Dual v C K J)) (offer : ∀ i ∉ X, Covers v C J i (R i))
    (outer : ∀ i ∉ X, Dual v C K J i (A i)) : False := by
  obtain ⟨ht,p,hp,H,seats,pay,high⟩ := inner
  obtain ⟨E,B,r,b,hr,_,hj,hk,paid,sw⟩ := old.dual cur hv u h8 hD hQ hJ hK hQJ hQK hJK
    ht hp seats (fun _ hi => high _ (mem_of_mem_erase (mem_of_mem_erase hi))) pay offer outer
  have nr : D ≠ J := by intro eq; have := hD.1; rw [eq,hJ.1] at this; contradiction
  refine a.double b paid sw (a.reach _ hr) ⟨D,?_,hD.1,riseD⟩ ?_
  · rw [hk]; exact hD.2
  rw [hj]
  exact a.rise generic old cur floor keep (by rw [hJ.1]; decide) nr

theorem menu (hv : ∀ i g, 0 ≤ v i g) (u : Partition C S T) (old : Freight X S D R)
    (hD : D.card = 2 ∧ D ⊆ C)
    (offers : ∀ J ∈ F, (J.card = 3 ∧ J ⊆ C) ∧ Disjoint D J ∧
      (∀ i ∉ X, Covers v C J i (R i)) ∧
      ∃ Q t, (Q.card = 2 ∧ Q ⊆ C) ∧ Disjoint Q D ∧ Disjoint Q J ∧
        Berth X T t Q (Total v C S J)) :
    ∃ A, Keeps v X R A ∧ ((Freight X S D A ∧ ∀ J ∈ F, Buys v X A J) ∨
      ∃ J ∈ F, Freight X S J A ∧ Buys v X A D) := by
  refine old.choose (by rw [hD.1]) (disjoint_left.mpr (fun _ hs hd => u.left hs (hD.2 hd))) ?_ ?_
  · intro J hJ
    obtain ⟨hc,sep,_⟩ := offers J hJ
    exact ⟨by rw [hc.1]; decide,disjoint_left.mpr (fun _ hs hj => u.left hs (hc.2 hj)),sep⟩
  intro J hJ k hk A keep both buys
  obtain ⟨hc,_,bill,Q,t,hQ,hQD,hQJ,ht,p,hp,H,seats,pay,high⟩ := offers J hJ
  have cur (i) (hi : i ∉ X) : Covers v C J i (A i) ∧ v i k ≤ value v i (A i) :=
    ⟨keep.guards bill _ hi,by simpa [value] using buys _ hi⟩
  obtain ⟨E,B,r,mob,hr,hrE,he,pairs,sw⟩ := old.mobile both hv u hk hD hQ hc hQD hQJ
    ht hp seats (fun i hi g hg => ⟨(high i hi g hg).1,(high i hi g hg).2 _ hk⟩)
    ⟨pay.1,pay.2 _ hk⟩ bill cur
  obtain ⟨q,hq,path⟩ := a.reach r hr
  exact a.optional q hq mob hrE (by rw [he,hc.1]) pairs sw path

theorem press_menu (hv : ∀ i g, 0 ≤ v i g) (u : Partition C S T) (old : Freight X S J R)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hD : D.card = 2 ∧ D ⊆ C) (hJ : J.card = 3 ∧ J ⊆ C)
    (hQD : Disjoint Q D) (hQJ : Disjoint Q J) (hDJ : Disjoint D J)
    (resD : D ⊆ N s) (resQ : Q ⊆ N s)
    (inner : Berth X T s Q (Total v C S J)) (offer : ∀ i ∉ X, Covers v C J i (R i)) :
    ∃ A, Keeps v X R A ∧ ((Freight X S J A ∧ Buys v X A D) ∨
      (Freight X S D A ∧ Buys v X A J)) := by
  have alt (K) (hK : K ∈ ({D} : Finset (Finset G))) :
      2 ≤ K.card ∧ Disjoint S K ∧ Disjoint J K := by
    rw [mem_singleton] at hK
    subst K
    exact ⟨hD.1.ge,disjoint_left.mpr (fun _ hs hd => u.left hs (hD.2 hd)),hDJ.symm⟩
  have sep : Disjoint S J := disjoint_left.mpr fun _ hs hj => u.left hs (hJ.2 hj)
  suffices ∃ A, Keeps v X R A ∧ ((Freight X S J A ∧
        ∀ K ∈ ({D} : Finset (Finset G)), Buys v X A K) ∨
        ∃ K ∈ ({D} : Finset (Finset G)), Freight X S K A ∧ Buys v X A J) by
    simpa using this
  refine old.choose (by rw [hJ.1]; decide) sep alt ?_
  rintro K hK k hk A keep both buys
  rw [mem_singleton] at hK
  subst K
  obtain ⟨ht,p,hp,H,seats,pay,high⟩ := inner
  apply both.swap.press a.toMenuGuard hv u hk hD hQ hJ hQD hQJ ht hp seats _
    ⟨pay.1,pay.2 _ hk⟩ resD resQ
  · exact fun i hi => ⟨keep.guards offer _ hi,by simpa [value] using buys _ hi⟩
  intro i hi g hg
  have h := high _ (mem_of_mem_erase (mem_of_mem_erase hi)) _ hg
  exact ⟨h.1,h.2 _ hk⟩

end Venue
#print axioms Venue.release
#print axioms Venue.swap
#print axioms Venue.menu
#print axioms Venue.press_menu
end EFXNPlusFive.FreeHole
