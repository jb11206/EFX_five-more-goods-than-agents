import EFXNPlusFive.FreeTandem

/-!
# Single-label and whole-packet moves in an exterior menu

All moves below use the same physical goods. In particular a missing
pure label can replace either active packet, or can move the omission
to the singleton currently held by a different row.
-/
namespace EFXNPlusFive.FreeHole
open Finset

variable {I G : Type*} [DecidableEq G] {X : Finset I} {S D J Q U : Finset G}
    {R : I → Finset G} {w : I} {g : G}

theorem Tandem.swap (a : Tandem X S D J R) : Tandem X S J D R := by
  obtain ⟨e,he,r,hr,her,hE,hR,hb⟩ := a.owner
  refine ⟨⟨r,hr,e,he,her.symm,hR,hE,fun i hi hir hie => hb i hi hie hir⟩,?_,a.unique⟩
  intro g
  rw [union_assoc,union_comm J D,← union_assoc]
  exact a.cover _

structure Region (X : Finset I) (U : Finset G) (R : I → Finset G) : Prop where
  cover : ∀ g, g ∈ U ↔ ∃ i ∉ X, g ∈ R i
  unique : ∀ i ∉ X, ∀ j ∉ X, ∀ g, g ∈ R i → g ∈ R j → i = j

variable [DecidableEq I]

theorem Region.update (a : Region X U R) (hw : w ∉ X)
    (hr : R w = D) (hd : Disjoint J (U \ D)) :
    Region X ((U \ D) ∪ J) (Function.update R w J) := by
  let Y := Function.update R w J
  have on : Y w = J := Function.update_self _ _ _
  have off (i) (hi : i ≠ w) : Y i = R i := Function.update_of_ne hi _ _
  have other (i) (hi : i ∉ X) (hne : i ≠ w) (g) (hg : g ∈ Y i) : g ∈ U \ D := by
    rw [off _ hne] at hg
    exact mem_sdiff.mpr ⟨(a.cover _).2 ⟨i,hi,hg⟩,
      fun h => hne (a.unique i hi w hw g hg (by rwa [hr]))⟩
  change Region X _ Y
  constructor
  · intro g
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨hu,hn⟩ := mem_sdiff.mp h
        obtain ⟨i,hi,he⟩ := (a.cover _).1 hu
        have hne : i ≠ w := fun e => hn (by rwa [e,hr] at he)
        exact ⟨i,hi,by rwa [off i hne]⟩
      exact ⟨w,hw,by rwa [on]⟩
    · rintro ⟨i,hi,h⟩
      by_cases he : i = w
      · rw [he,on] at h; exact mem_union_right _ h
      exact mem_union_left _ (other _ hi he _ h)
  · intro i hi j hj g hgi hgj
    by_cases hiw : i = w
    · rw [hiw,on] at hgi
      by_cases hjw : j = w
      · exact hiw.trans hjw.symm
      exact (disjoint_left.mp hd hgi (other _ hj hjw _ hgj)).elim
    by_cases hjw : j = w
    · rw [hjw,on] at hgj
      exact (disjoint_left.mp hd hgj (other _ hi hiw _ hgi)).elim
    rw [off i hiw] at hgi; rw [off j hjw] at hgj
    exact a.unique i hi j hj _ hgi hgj

theorem Freight.change (a : Freight X S D R) (hw : w ∉ X) (hr : R w = D)
    (h2 : 2 ≤ D.card) (sep : Disjoint S D) (fresh : Disjoint S J) :
    Freight X S J (Function.update R w J) := by
  obtain ⟨e,he,hE,hb⟩ := a.owner
  have heq : w = e := by
    by_contra hne
    obtain ⟨x,_,he'⟩ := hb _ hw hne
    rw [hr] at he'
    rw [he',card_singleton] at h2
    omega
  subst e
  have hy : (S ∪ D) \ D = S := by
    ext x; simp only [mem_sdiff,mem_union]; have : x ∈ S → x ∉ D := fun h => disjoint_left.mp sep h; tauto
  have b : Region X (S ∪ D) R := ⟨a.cover,a.unique⟩
  have z := b.update hw hr (show Disjoint J ((S ∪ D) \ D) by rw [hy]; exact fresh.symm)
  rw [hy] at z
  refine ⟨⟨w,hw,Function.update_self _ _ _,?_⟩,z.cover,z.unique⟩
  intro i hi hne
  rw [Function.update_of_ne hne]
  exact hb _ hi hne

theorem Tandem.close (a : Tandem X (S.erase g) D J R)
    (hg : g ∈ S) (sep : Disjoint S D) (sep' : Disjoint S J) (diff : Disjoint D J)
    (hw : w ∉ X) (hr : R w = D) (h2 : 2 ≤ D.card) :
    Freight X S J (Function.update R w {g}) := by
  obtain ⟨e,he,r,hR,her,hE,hJ,hb⟩ := a.owner
  have heq : w = e := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
    exact a.unique _ hw _ he x (by rwa [hr]) (by rwa [hE])
  subst e
  have hy : (S.erase g ∪ D ∪ J) \ D = S.erase g ∪ J := by
    ext x; simp only [mem_sdiff,mem_union,mem_erase]
    have h1 : x ∈ S → x ∉ D := fun h => disjoint_left.mp sep h
    have h2 : x ∈ J → x ∉ D := fun h => disjoint_right.mp diff h
    tauto
  have b : Region X (S.erase g ∪ D ∪ J) R := ⟨a.cover,a.unique⟩
  have hsep : Disjoint ({g} : Finset G) ((S.erase g ∪ D ∪ J) \ D) := by
    rw [hy]; simp [disjoint_left.mp sep' hg]
  have z := b.update hw hr hsep
  have he' : S.erase g ∪ J ∪ {g} = S ∪ J := by ext x; simp; grind
  rw [hy,he'] at z
  refine ⟨⟨r,hR,by rwa [Function.update_of_ne her.symm],?_⟩,z.cover,z.unique⟩
  intro i hi hir
  by_cases hiw : i = w
  · exact ⟨g,hg,by rw [hiw,Function.update_self]⟩
  obtain ⟨u,hu,he⟩ := hb _ hi hiw hir
  exact ⟨u,mem_of_mem_erase hu,by rwa [Function.update_of_ne hiw]⟩

theorem Tandem.relay (a : Tandem X (S.erase g) D J R)
    (hg : g ∈ S) (sep : Disjoint S D) (sep' : Disjoint S J)
    (hw : w ∉ X) {x : G} (hx : x ∈ S.erase g) (hr : R w = {x}) :
    Tandem X (S.erase x) D J (Function.update R w {g}) := by
  obtain ⟨e,he,r,hR,her,hE,hJ,hb⟩ := a.owner
  have hxs := mem_of_mem_erase hx
  have hnD := disjoint_left.mp sep hxs
  have hnJ := disjoint_left.mp sep' hxs
  have hngD := disjoint_left.mp sep hg
  have hngJ := disjoint_left.mp sep' hg
  have hew : e ≠ w := fun h => hnD (by rw [← hE,h,hr]; exact mem_singleton_self _)
  have hrw : r ≠ w := fun h => hnJ (by rw [← hJ,h,hr]; exact mem_singleton_self _)
  have b : Region X (S.erase g ∪ D ∪ J) R := ⟨a.cover,a.unique⟩
  have hsep : Disjoint ({g} : Finset G) ((S.erase g ∪ D ∪ J) \ {x}) := by
    simp [hngD,hngJ]
  have z := b.update hw hr hsep
  have he' : (S.erase g ∪ D ∪ J) \ {x} ∪ {g} = S.erase x ∪ D ∪ J := by
    have := (mem_erase.mp hx).1
    ext y; simp; grind
  rw [he'] at z
  refine ⟨⟨e,he,r,hR,her,by rwa [Function.update_of_ne hew],
    by rwa [Function.update_of_ne hrw],?_⟩,z.cover,z.unique⟩
  intro i hi hie hir
  by_cases hiw : i = w
  · exact ⟨g,mem_erase.mpr ⟨(mem_erase.mp hx).1.symm,hg⟩,by rw [hiw,Function.update_self]⟩
  obtain ⟨u,hu,heu⟩ := hb _ hi hie hir
  have hne : u ≠ x := fun h => hiw (a.unique _ hi _ hw x
    (by rw [heu,h]; simp) (by rw [hr]; simp))
  exact ⟨u,mem_erase.mpr ⟨hne,mem_of_mem_erase hu⟩,by rwa [Function.update_of_ne hiw]⟩

#print axioms Freight.change
#print axioms Tandem.close
#print axioms Tandem.relay
end EFXNPlusFive.FreeHole
