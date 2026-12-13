import EFXNPlusFive.FreeTandem
import EFXNPlusFive.FreeOptional

/-!
# A reserved inner pair and fixed physical pure seats

The reserved assignment is kept identical in a same-vacancy switch.
The inner price predicate can be a common deletion-head threshold or
the stronger threshold also buying a fresh exterior singleton.
-/
namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [DecidableEq I]
    {X : Finset I} {T S Q D J K U : Finset G} {p t i : I}
    {H V R : I → Finset G} {g : G}

structure Rack (X : Finset I) (T Q : Finset G) (t p : I) (V : I → Finset G) : Prop where
  hole : t ∈ X
  active : p ∈ X.erase t
  pair : V p = Q
  bare : ∀ i ∈ X.erase t, i ≠ p → ∃ g ∈ T, V i = {g}
  cover : ∀ g, g ∈ T ∪ Q ↔ ∃ i ∈ X.erase t, g ∈ V i
  unique : ∀ i ∈ X.erase t, ∀ j ∈ X.erase t, ∀ g, g ∈ V i → g ∈ V j → i = j

theorem rack_of_seats (ht : t ∈ X) (hp : p ∈ X.erase t)
    (seats : Seats H ((X.erase t).erase p) T) (dis : Disjoint T Q)
    (pay : I → Finset G → Prop) (hq : pay p Q)
    (hf : ∀ i ∈ X, ∀ g ∈ H i, pay i {g}) :
    ∃ V, Rack X T Q t p V ∧ ∀ i ∈ X.erase t, pay i (V i) := by
  obtain ⟨b,hinj,he,him⟩ := seats
  let Y := (X.erase t).erase p
  let V (i) := if hi : i ∈ Y then ({b ⟨i,hi⟩} : Finset G) else Q
  have hpair : V p = Q := dite_eq_right (notMem_erase _ _)
  have pure (i) (hi : i ∈ Y) : b ⟨i,hi⟩ ∈ T ∧ V i = {b ⟨i,hi⟩} := by
    rw [← him]
    exact ⟨mem_image_of_mem _ (mem_attach _ _),dite_eq_left hi⟩
  have bare (i) (hi : i ∈ X.erase t) (hip : i ≠ p) : ∃ g ∈ T, V i = {g} :=
    ⟨_,pure _ (mem_erase.mpr ⟨hip,hi⟩)⟩
  refine ⟨V,⟨ht,hp,hpair,bare,?_,?_⟩,?_⟩
  · intro g
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · rw [← him] at h
        obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact ⟨j,mem_of_mem_erase j.2,by rw [(pure j j.2).2]; exact mem_singleton_self _⟩
      exact ⟨p,hp,by rwa [hpair]⟩
    · rintro ⟨i,hi,hg⟩
      by_cases hip : i = p
      · rw [hip,hpair] at hg; exact mem_union_right _ hg
      obtain ⟨x,hx,hv⟩ := bare i hi hip
      rw [hv,mem_singleton] at hg
      exact mem_union_left _ (hg.symm ▸ hx)
  · intro i hi j hj g hgi hgj
    have outside (i) (hi : i ∈ X.erase t) (hne : i ≠ p) (hg : g ∈ V i) : g ∈ T := by
      obtain ⟨x,hx,e⟩ := bare i hi hne
      rw [e,mem_singleton] at hg
      exact hg.symm ▸ hx
    by_cases hip : i = p
    · rw [hip,hpair] at hgi
      by_cases hjp : j = p
      · exact hip.trans hjp.symm
      exact (disjoint_left.mp dis (outside j hj hjp hgj) hgi).elim
    by_cases hjp : j = p
    · rw [hjp,hpair] at hgj
      exact (disjoint_left.mp dis (outside i hi hip hgi) hgj).elim
    rw [(pure i (mem_erase.mpr ⟨hip,hi⟩)).2,mem_singleton] at hgi
    rw [(pure j (mem_erase.mpr ⟨hjp,hj⟩)).2,mem_singleton] at hgj
    exact congrArg Subtype.val (hinj (hgi.symm.trans hgj))
  · intro i hi
    by_cases hip : i = p
    · rw [hip,hpair]; exact hq
    rw [(pure i (mem_erase.mpr ⟨hip,hi⟩)).2]
    exact hf i (mem_of_mem_erase hi) _ (he _)

def combine (X : Finset I) (t : I) (V R : I → Finset G) (K : Finset G) (i : I) :=
  if i = t then K else if i ∈ X then V i else R i

omit [DecidableEq G] in
theorem combine_on : combine X t V R K t = K := ite_eq_left rfl

omit [DecidableEq G] in
theorem combine_in (hi : i ∈ X.erase t) : combine X t V R K i = V i := by
  obtain ⟨hne,hx⟩ := mem_erase.mp hi
  simp [combine,hne,hx]

omit [DecidableEq G] in
theorem combine_out (ht : t ∈ X) (hi : i ∉ X) : combine X t V R K i = R i := by
  have hne : i ≠ t := fun e => hi (e.symm ▸ ht)
  simp [combine,hne,hi]

theorem Rack.merge (a : Rack X T Q t p V)
    (cover : ∀ g, g ∈ U ↔ ∃ i ∉ X, g ∈ R i)
    (uniq : ∀ i ∉ X, ∀ j ∉ X, ∀ g, g ∈ R i → g ∈ R j → i = j)
    (sep : Disjoint (T ∪ Q) U) (kh : Disjoint K ((T ∪ Q) ∪ U)) :
    (∀ g, g ∈ (T ∪ Q) ∪ U ∪ K ↔ ∃ i, g ∈ combine X t V R K i) ∧
      ∀ i j g, g ∈ combine X t V R K i → g ∈ combine X t V R K j → i = j := by
  let F := combine X t V R K
  have split (g : G) (i : I) (h : g ∈ F i) :
      (i = t ∧ g ∈ K) ∨ (i ∈ X.erase t ∧ g ∈ V i ∧ g ∈ T ∪ Q) ∨
        (i ∉ X ∧ g ∈ R i ∧ g ∈ U) := by
    change g ∈ combine X t V R K i at h
    by_cases he : i = t
    · rw [he,combine_on] at h; exact Or.inl ⟨he,h⟩
    by_cases hi : i ∈ X
    · have hm := mem_erase.mpr ⟨he,hi⟩
      rw [combine_in hm] at h
      exact Or.inr (Or.inl ⟨hm,h,(a.cover _).mpr ⟨i,hm,h⟩⟩)
    rw [combine_out a.hole hi] at h
    exact Or.inr (Or.inr ⟨hi,h,(cover _).mpr ⟨i,hi,h⟩⟩)
  constructor
  · intro g
    constructor
    · intro h
      rw [mem_union,mem_union] at h
      rcases h with (h | h) | h
      · obtain ⟨i,hi,hg⟩ := (a.cover g).mp h
        exact ⟨i,by rwa [combine_in hi]⟩
      · obtain ⟨i,hi,hg⟩ := (cover g).mp h
        exact ⟨i,by rwa [combine_out a.hole hi]⟩
      exact ⟨t,by rwa [combine_on]⟩
    · rintro ⟨i,h⟩
      rcases split _ _ h with ⟨_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_union_left _ h)
      exact mem_union_left _ (mem_union_right _ h)
  · intro i j g hgi hgj
    have h1 (h : g ∈ K) (h' : g ∈ T ∪ Q) := disjoint_left.mp kh h (mem_union_left _ h')
    have h2 (h : g ∈ K) (h' : g ∈ U) := disjoint_left.mp kh h (mem_union_right _ h')
    have h3 (h : g ∈ T ∪ Q) (h' : g ∈ U) := disjoint_left.mp sep h h'
    rcases split _ _ hgi with ⟨hi,h⟩ | ⟨hi,oi,h⟩ | ⟨hi,oi,h⟩ <;>
      rcases split _ _ hgj with ⟨hj,h'⟩ | ⟨hj,oj,h'⟩ | ⟨hj,oj,h'⟩
    · exact hi.trans hj.symm
    · exact (h1 h h').elim
    · exact (h2 h h').elim
    · exact (h1 h' h).elim
    · exact a.unique _ hi _ hj _ oi oj
    · exact (h3 h h').elim
    · exact (h2 h' h).elim
    · exact (h3 h' h).elim
    · exact uniq _ hi _ hj _ oi oj

#print axioms rack_of_seats
#print axioms Rack.merge
end EFXNPlusFive.FreeHole
