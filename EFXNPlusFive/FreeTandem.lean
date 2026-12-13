import EFXNPlusFive.FreeFreight
import EFXNPlusFive.FreeSwitch

/-!
# Replacing one exterior singleton by a second physical packet

The two receipts are held at different rows. The singleton payment
at the missing label is an additional requirement, not part of the
physical inventory itself.
-/
namespace EFXNPlusFive.FreeHole
open Finset

variable {I G : Type*} [DecidableEq G] {X : Finset I} {S D J : Finset G}
    {R : I → Finset G} {w : I} {g : G}

structure Tandem (X : Finset I) (S D J : Finset G) (R : I → Finset G) : Prop where
  owner : ∃ e ∉ X, ∃ r ∉ X, e ≠ r ∧ R e = D ∧ R r = J ∧
    ∀ i ∉ X, i ≠ e → i ≠ r → ∃ g ∈ S, R i = {g}
  cover : ∀ g, g ∈ S ∪ D ∪ J ↔ ∃ i ∉ X, g ∈ R i
  unique : ∀ i ∉ X, ∀ j ∉ X, ∀ g, g ∈ R i → g ∈ R j → i = j

theorem Freight.replace [DecidableEq I] (a : Freight X S D R) (hw : w ∉ X)
    (hD : 2 ≤ D.card) (hR : R w = {g}) (hJ : Disjoint J (S ∪ D)) :
    g ∈ S ∧ Tandem X (S.erase g) D J (Function.update R w J) := by
  obtain ⟨e,he,hE,hr⟩ := a.owner
  have hwe : w ≠ e := by
    intro h
    rw [h,hE] at hR
    rw [hR,card_singleton] at hD
    omega
  have hgw : g ∈ R w := by rw [hR]; exact mem_singleton_self _
  obtain ⟨u,hu,hwu⟩ := hr w hw hwe
  have hgs : g ∈ S := (singleton_inj.mp (hwu.symm.trans hR)) ▸ hu
  have other (i) (hi : i ∉ X) (hw' : i ≠ w) (x) (hx : x ∈ R i) :
      x ∈ S.erase g ∪ D := by
    rcases mem_union.mp ((a.cover _).2 ⟨i,hi,hx⟩) with h | h
    · exact mem_union_left _ (mem_erase.mpr
        ⟨fun heq => hw' (a.unique i hi w hw g (heq ▸ hx) hgw),h⟩)
    exact mem_union_right _ h
  let V := Function.update R w J
  have on : V w = J := Function.update_self _ _ _
  have off (i) (hi : i ≠ w) : V i = R i := Function.update_of_ne hi _ _
  have apart (i) (hi : i ∉ X) (hwi : i ≠ w) (x) (hx : x ∈ V i) (hx' : x ∈ J) : False :=
    disjoint_left.mp hJ hx' ((a.cover _).2 ⟨i,hi,by rwa [← off i hwi]⟩)
  refine ⟨hgs,⟨e,he,w,hw,hwe.symm,(off _ hwe.symm).trans hE,on,?_⟩,?_,?_⟩
  · intro i hi hie hiw
    obtain ⟨x,hx,hRx⟩ := hr i hi hie
    have hne : x ≠ g := fun h => hiw (a.unique i hi w hw g (by rw [hRx,h]; simp) hgw)
    exact ⟨x,mem_erase.mpr ⟨hne,hx⟩,(off _ hiw).trans hRx⟩
  · intro x
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · obtain ⟨hxg,hx⟩ := mem_erase.mp h
          obtain ⟨i,hi,hix⟩ := (a.cover _).mp (mem_union_left _ hx)
          have hne : i ≠ w := fun heq => hxg (mem_singleton.mp (by rwa [heq,hR] at hix))
          exact ⟨i,hi,by change x ∈ V i; rwa [off i hne]⟩
        · exact ⟨e,he,by change x ∈ V e; rwa [off e hwe.symm,hE]⟩
      exact ⟨w,hw,by change x ∈ V w; rwa [on]⟩
    · rintro ⟨i,hi,hxi⟩
      change x ∈ V i at hxi
      by_cases h : i = w
      · rw [h,on] at hxi; exact mem_union_right _ hxi
      rw [off i h] at hxi; exact mem_union_left _ (other i hi h _ hxi)
  · intro i hi j hj x hxi hxj
    change x ∈ V i at hxi
    change x ∈ V j at hxj
    by_cases hiw : i = w
    · rw [hiw,on] at hxi
      by_cases hjw : j = w
      · exact hiw.trans hjw.symm
      exact (apart _ hj hjw _ hxj hxi).elim
    by_cases hjw : j = w
    · rw [hjw,on] at hxj
      exact (apart _ hi hiw _ hxi hxj).elim
    rw [off i hiw] at hxi
    rw [off j hjw] at hxj
    exact a.unique i hi j hj x hxi hxj

#print axioms Freight.replace
end EFXNPlusFive.FreeHole
