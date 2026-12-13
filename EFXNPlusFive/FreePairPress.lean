import EFXNPlusFive.FreeMenuGuard
import EFXNPlusFive.FreeFreightBill

/-!
# The reverse exterior pressure: a triple was already seated

No old placement of the newly added pair is needed, and no price of
the missing pure label is inferred from its physical existence. The
two actual pair receipts must belong to the original unassigned quartet.
-/
namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [Fintype G] [Fintype I] [DecidableEq I]
    {X P : Finset I} {T S Q C D J : Finset G} {p t : I} {H N A : I → Finset G}
    {k : G} {v : I → G → ℝ}

theorem Tandem.press (guard : MenuGuard v C t P N) (b : Tandem X (S.erase k) D J A)
    (hv : ∀ i g, 0 ≤ v i g) (u : Partition C S T) (hk : k ∈ S)
    (hD : D.card = 2 ∧ D ⊆ C) (hQ : Q.card = 2 ∧ Q ⊆ C) (hJ : J.card = 3 ∧ J ⊆ C)
    (hQD : Disjoint Q D) (hQJ : Disjoint Q J)
    (ht : t ∈ X) (hp : p ∈ X.erase t)
    (seats : Seats H ((X.erase t).erase p) T)
    (high : ∀ i ∈ (X.erase t).erase p, ∀ g ∈ H i, Covers v C J i {g} ∧ v i k ≤ value v i {g})
    (payQ : Covers v C J p Q ∧ v p k ≤ value v p Q)
    (resD : D ⊆ N t) (resQ : Q ⊆ N t)
    (cur : ∀ i ∉ X, Covers v C J i (A i) ∧ v i k ≤ value v i (A i)) : False := by
  obtain ⟨V,x,pay⟩ := rack_sharp ht hp seats
    (disjoint_left.mpr (fun _ ht' hq => u.right ht' (hQ.2 hq)))
    (fun i L => Covers v C J i L ∧ v i k ≤ value v i L) payQ high
  obtain ⟨e,he,r,hr,her,hE,hR,hbare⟩ := b.owner
  have hU : Disjoint (T ∪ Q) (S.erase k ∪ D ∪ J) := by
    have hd := u.separate hQ.2 (union_subset hD.2 hJ.2) (disjoint_union_right.mpr ⟨hQD,hQJ⟩)
    rw [union_assoc]
    exact Disjoint.mono_right (union_subset_union (erase_subset _ _) Subset.rfl) hd
  have hK : Disjoint ({k} : Finset G) ((T ∪ Q) ∪ (S.erase k ∪ D ∪ J)) := by
    have hkT := disjoint_left.mp u.sep hk
    have hkQ : k ∉ Q := fun h => u.left hk (hQ.2 h)
    have hkD : k ∉ D := fun h => u.left hk (hD.2 h)
    have hkJ : k ∉ J := fun h => u.left hk (hJ.2 h)
    simp [hkT,hkQ,hkD,hkJ]
  obtain ⟨cover,uniq⟩ := x.merge b.cover b.unique hU hK
  let B := combine X t V A {k}
  let E : Finset I := {p,e,r}
  have hpe : p ≠ e := fun h => he (h ▸ mem_of_mem_erase hp)
  have hpr : p ≠ r := fun h => hr (h ▸ mem_of_mem_erase hp)
  have hte : t ≠ e := fun h => he (h ▸ ht)
  have htr : t ≠ r := fun h => hr (h ▸ ht)
  have Bp : B p = Q := (combine_in hp).trans x.pair
  have Be : B e = D := (combine_out ht he).trans hE
  have Br : B r = J := (combine_out ht hr).trans hR
  have Bt : B t = {k} := combine_on
  have hb : ∀ i ∉ E, ∃ g ∉ C, B i = {g} := by
    intro i hi
    by_cases hit : i = t
    · exact ⟨k,u.left hk,by rw [hit,Bt]⟩
    by_cases hix : i ∈ X
    · have hm := mem_erase.mpr ⟨hit,hix⟩
      obtain ⟨g,hg,h⟩ := x.bare _ hm (fun h' => hi (by simp [E,h']))
      exact ⟨g,u.right hg,(combine_in hm).trans h⟩
    obtain ⟨g,hg,h⟩ := hbare _ hix (fun h' => hi (by simp [E,h'])) (fun h' => hi (by simp [E,h']))
    exact ⟨g,u.left (mem_of_mem_erase hg),(combine_out ht hix).trans h⟩
  have ho (g) (hg : g ∉ C) : ∃ i, g ∈ B i := by
    apply (cover g).mp
    by_cases hgk : g = k
    · exact mem_union_right _ (mem_singleton.mpr hgk)
    have h : g ∈ S ∪ T := by rw [u.union]; exact mem_sdiff.mpr ⟨mem_univ _,hg⟩
    rcases mem_union.mp h with hs | ht'
    · exact mem_union_left _ (mem_union_right _
        (mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hgk,hs⟩))))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ ht'))
  have hpairs (i) (hi : i ∈ E) (hir : i ≠ r) : (B i).card = 2 ∧ B i ⊆ C := by
    simp only [E,mem_insert,mem_singleton] at hi
    rcases hi with h | h | h
    · rw [h,Bp]; exact hQ
    · rw [h,Be]; exact hD
    contradiction
  have mob : Mobile v C k t E B := by
    refine ⟨card_eq_three.mpr ⟨p,e,r,hpe,hpr,her,rfl⟩,?_,u.left hk,Bt,?_,hb,ho,uniq,?_⟩
    · simp [E,hte,htr,(mem_erase.mp hp).1.symm]
    · intro j hj
      by_cases hjr : j = r
      · rw [hjr,Br,hJ.1]; exact ⟨by decide,hJ.2⟩
      obtain ⟨hc,hs⟩ := hpairs _ hj hjr
      exact ⟨hc.ge,hs⟩
    · intro i hi
      have hpay : Covers v C J i (B i) ∧ v i k ≤ value v i (B i) :=
        x.pay (fun j L => Covers v C J j L ∧ v j k ≤ value v j L) pay cur _ hi
      refine ⟨⟨hpay.1.1,hpay.2⟩,?_⟩
      intro j g hg
      by_cases hjr : j = r
      · rw [hjr,Br] at hg ⊢; exact hpay.1.2 _ hg
      by_cases hj : j ∈ E
      · obtain ⟨hc,hsub⟩ := hpairs j hj hjr
        have h1 : ((B j).erase g).card = 1 := by rw [card_erase_of_mem hg,hc]
        obtain ⟨y,hy⟩ := card_eq_one.mp h1
        have hym : y ∈ B j := mem_of_mem_erase
          (show y ∈ (B j).erase g by rw [hy]; exact mem_singleton_self _)
        simpa [hy,value] using hpay.1.1 _ (hsub hym)
      obtain ⟨y,_,hy⟩ := hb j hj
      rw [hy,mem_singleton] at hg
      rw [hy,hg,erase_singleton]
      simpa [value] using value_nonnegative v hv i (B i)
  apply guard.press mob (show r ∈ E by simp [E]) (by rw [Br,hJ.1])
    (fun i hi h => (hpairs _ hi h).1)
  intro i hi hir
  simp only [E,mem_insert,mem_singleton] at hi
  rcases hi with h | h | h
  · rw [h,Bp]; exact resQ
  · rw [h,Be]; exact resD
  contradiction

#print axioms Tandem.press
end EFXNPlusFive.FreeHole
