import EFXNPlusFive.OneSideLow
import EFXNPlusFive.Quartet

/-!
# The exterior pivot on the actual initial assignment

The pivot may hold a pure label eligible in A. Moving down a real
strict path to it releases an active packet and leaves all other exterior
receipts untouched. No purity condition is imposed on a path in A.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour Early
open EFXNPlusFive.Quartet (Clear Walk Route)

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {A : Finset I} {h : G} {f : I → G}
    {rank : I → ℕ} {B : I → Finset G} {r : I}

def Buy (v : I → G → ℝ) (B : I → Finset G) (i j : I) : Prop :=
  value v i (B i) < value v i (B j)

omit [DecidableEq I] in
theorem clear_buy (w : Initial322 v rank B) : Clear (Buy v B) := by
  classical
  obtain ⟨d,hs⟩ := selected_322 w
  intro S hne
  by_contra hn
  push Not at hn
  have ex (j) : ∃ i, j ∈ S → i ∈ S ∧ Buy v B i j := by
    by_cases hj : j ∈ S
    · obtain ⟨i,hi,hgt⟩ := hn j hj
      exact ⟨i,fun _ => ⟨hi,hgt⟩⟩
    · exact ⟨j,fun h => (hj h).elim⟩
  choose p hp using ex
  exact hs.no_strict_rotation S hne p B (fun j hj => (hp j hj).1) (fun j _ => hs.seated j)
    (fun j _ _ hjk _ => (Local.old B j).sep w.toAdmissible hjk)
    (fun j _ k _ hne' => (Local.old B j).sep w.toAdmissible
      (fun he => hne' (congrArg p he)))
    (fun j hj => (hp j hj).2) (fun j _ i => w.efx i j)

omit [DecidableEq I] in
theorem bare_buyer (w : Initial322 v rank B) (hv : ∀ i g, 0 ≤ v i g)
    {j : I} (hj : j ∉ active B) : ∃ i, Buy v B i j := by
  obtain ⟨d,hs⟩ := selected_322 w
  by_contra hn
  have hne : (free B).Nonempty := card_pos.mp (by rw [w.lone]; omega)
  exact hj (hs.sources_active hv hne (mem_sources.mpr hn))

/-- Outside A all seats except r carry exclusive pure labels. -/
structure Pivot (v : I → G → ℝ) (B : I → Finset G) (A : Finset I) (r : I) : Prop where
  out : r ∉ A
  bare : ∀ j ∉ A, j ≠ r → j ∉ active B
  closed : ∀ j ∉ A, j ≠ r → ∀ i, Buy v B i j → i ∉ A

theorem Cut.pivot (c : Cut (eligible v (core B)) f A h)
    (w : Initial322 v rank B) : ∃ r, Pivot v B A r := by
  classical
  let O := univ \ A
  let U := (univ \ core B) \ A.biUnion (eligible v (core B))
  have hcount : O.card = U.card + 1 := by
    have he := c.outside_card
    rw [w.three.eligible_union] at he
    exact he
  have own (x : ↥U) : ∃ j ∈ O, j ∉ active B ∧ B j = {x.1} ∧
      ∀ i, Buy v B i j → i ∉ A := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp x.2
    have hxC := (mem_sdiff.mp hx).2
    obtain ⟨j,hj⟩ := w.three.outside _ hxC
    have hbare : j ∉ active B := fun ha => hxC (sub_core ha hj)
    obtain ⟨y,_,he⟩ := w.three.bare j hbare
    rw [he,mem_singleton] at hj
    have hb : B j = {x.1} := by rw [he,hj]
    have hno (i) (hi : value v i (B i) ≤ value v i (B j)) : i ∉ A := by
      intro ha
      have hval : value v i (B i) ≤ v i x.1 := by simpa [hb,value] using hi
      exact hn (mem_biUnion.mpr ⟨i,ha,mem_eligible.mpr
        ⟨hxC,fun g hg => (w.three.paid i g hg).trans hval⟩⟩)
    exact ⟨j,mem_sdiff.mpr ⟨mem_univ _,hno j le_rfl⟩,hbare,hb,
      fun i hi => hno i (le_of_lt hi)⟩
  choose j hj hbare he hclose using own
  have hinj : Function.Injective j := by
    intro x y heq
    have hx := he x
    rw [heq,he y,singleton_inj] at hx
    exact Subtype.ext hx.symm
  have hsub : U.attach.image j ⊆ O := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact hj x
  have hc : (O \ U.attach.image j).card = 1 := by
    rw [card_sdiff_of_subset hsub,card_image_of_injective _ hinj,card_attach,hcount]
    omega
  obtain ⟨r,hr⟩ := card_eq_one.mp hc
  have hro : r ∈ O := (mem_sdiff.mp
    (show r ∈ O \ U.attach.image j by rw [hr]; exact mem_singleton_self _)).1
  have hmem (i) (hi : i ∉ A) (hir : i ≠ r) : ∃ x, j x = i := by
    have him : i ∈ U.attach.image j := by
      by_contra hn
      have hd : i ∈ O \ U.attach.image j :=
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hi⟩,hn⟩
      rw [hr,mem_singleton] at hd
      exact hir hd
    obtain ⟨x,_,hx⟩ := mem_image.mp him
    exact ⟨x,hx⟩
  refine ⟨r,(mem_sdiff.mp hro).2,?_,?_⟩
  · intro i hi hir
    obtain ⟨x,rfl⟩ := hmem i hi hir
    exact hbare x
  · intro i hi hir
    obtain ⟨x,rfl⟩ := hmem i hi hir
    exact hclose x

namespace Pivot
variable (e : Pivot v B A r)
include e

omit [DecidableEq I] [DecidableEq G] [Fintype G] in
theorem active_owner {p : I} (hp : p ∈ active B) (hpa : p ∉ A) : p = r :=
  by_contra fun hn => e.bare p hpa hn hp

omit [DecidableEq I] in
theorem reaches (w : Initial322 v rank B) (hv : ∀ i g, 0 ≤ v i g)
    {j : I} (hj : j ∉ A) : Walk (Buy v B) r j := by
  let R (i k : I) := i ∉ A ∧ k ∉ A ∧ Buy v B i k
  have clr : Clear R := by
    intro S hS
    obtain ⟨i,hi,hno⟩ := clear_buy w S hS
    exact ⟨i,hi,fun k hk h => hno k hk h.2.2⟩
  obtain ⟨s,hno,hs⟩ := Quartet.source_path clr j
  have hsa : s ∉ A := by
    rcases hs.cases_head with he | ⟨k,hk,_⟩
    · exact he.symm ▸ hj
    · exact hk.1
  have hsr : s = r := by
    by_contra hn
    obtain ⟨k,hk⟩ := bare_buyer w hv (e.bare s hsa hn)
    exact hno k ⟨e.closed s hsa hn k hk,hsa,hk⟩
  rw [← hsr]
  exact Relation.ReflTransGen.mono (show R ≤ Buy v B from fun _ _ h => h.2.2) s j hs

omit [DecidableEq I] in
/-- Release one active packet at the pivot while retaining the actual
outside seats and improving each moved inside row strictly. -/
theorem release (w : Initial322 v rank B) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ σ : Equiv.Perm I, σ r ∈ active B ∧
      (∀ i, i ≠ r → σ i = i ∨ Buy v B i (σ i)) ∧
      (∀ i ∉ A, i ≠ r → σ i = i) := by
  by_cases hr : r ∈ active B
  · exact ⟨Equiv.refl _,hr,fun _ _ => Or.inl rfl,fun _ _ _ => rfl⟩
  obtain ⟨s,hno,hpath⟩ := Quartet.source_path (clear_buy w) r
  have hsa : s ∈ active B := by
    by_contra hn
    obtain ⟨i,hi⟩ := bare_buyer w hv hn
    exact hno i hi
  obtain ⟨σ,hσ⟩ := Quartet.route (clear_buy w) hpath
  refine ⟨σ,by rw [hσ.endslot]; exact hsa,hσ.loose,?_⟩
  intro j hj hjr
  by_contra hn
  have hjr' := (hσ.along j hn).2
  rcases hjr'.cases_head with he | ⟨k,hk,hkr⟩
  · exact hjr he
  · exact Quartet.no_loop (clear_buy w) (hkr.trans (e.reaches w hv hj)) hk
end Pivot

#print axioms Cut.pivot
#print axioms Pivot.release
end EFXNPlusFive.OneSide
