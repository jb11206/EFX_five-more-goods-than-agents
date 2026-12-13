import EFXNPlusFive.EarlyOrbit
import EFXNPlusFive.ThreeDefect

/-!
# Actual paid-three and paid-four entrances

The exact priority order survives into the initial 322 branch. It may be
restricted to any subdomain of admissible maps that contains this same
witness. It is not transferred to a reordered list or to a different
maximiser: either such change requires a fresh argument.
-/
namespace EFXNPlusFive.Early
open Finset

variable {I G : Type*} [Fintype G] {v : I → G → ℝ} {B : I → Finset G}
    {rank : I → ℕ}

theorem rowScore_lt_iff {i : I} {S T : Finset G} :
    rowScore v i S < rowScore v i T ↔ Better v i S T := by
  classical
  refine ⟨?_,fun h => h.score_lt⟩
  intro hlt
  by_contra hn
  have hval : value v i T ≤ value v i S := le_of_not_gt (fun h => hn (Or.inl h))
  have hsize (he : value v i T = value v i S) : T.card ≤ S.card :=
    le_of_not_gt (fun h => hn (Or.inr ⟨he.symm,h⟩))
  apply (not_lt_of_ge _ hlt)
  apply card_le_card
  intro U hU
  obtain ⟨hu,hw⟩ := mem_filter.mp hU
  refine mem_filter.mpr ⟨hu,?_⟩
  rcases hw with hw | ⟨he,hc⟩
  · exact Or.inl (hw.trans_le hval)
  · rcases lt_or_eq_of_le hval with h | h
    · exact Or.inl (he.trans_lt h)
    · exact Or.inr ⟨he.trans h,hc.trans_le (hsize h)⟩

variable [gDec : DecidableEq G]

/-- The *full* priority certificate, stronger than the two Pareto
consequences used in the early orbit argument. -/
structure LexSelected (v : I → G → ℝ) (rank : I → ℕ) (B : I → Finset G)
    : Prop extends Admissible v B where
  injective : Function.Injective rank
  priority : PriorityMax rank (fun C i => rowScore v i (C i)) (Admissible v) B

theorem LexSelected.earlier_loss (h : LexSelected v rank B)
    {C : I → Finset G} (hc : Admissible v C) {i : I}
    (hbetter : Better v i (B i) (C i)) :
    ∃ j, rank j < rank i ∧ Better v j (C j) (B j) := by
  obtain ⟨j,hj,hlose⟩ := h.priority C hc i hbetter.score_lt
  exact ⟨j,hj,rowScore_lt_iff.mp hlose⟩

/-- This is precisely the allowed fixed-domain restriction of the original
selector, not an assertion about a new order or a different witness. -/
theorem LexSelected.restrict (h : LexSelected v rank B) (D : (I → Finset G) → Prop)
    (hb : D B) (had : ∀ C, D C → Admissible v C) :
    D B ∧ PriorityMax rank (fun C i => rowScore v i (C i)) D B :=
  ⟨hb,fun C hc => h.priority C (had C hc)⟩

/-- A conventional strict utility comparison: the earlier loss can be
a cardinality loss only if the other packet is strictly smaller at tied value. -/
theorem LexSelected.strict_earlier (h : LexSelected v rank B)
    {C : I → Finset G} (hc : Admissible v C) {i : I}
    (hbetter : value v i (B i) < value v i (C i)) :
    ∃ j, rank j < rank i ∧
      (value v j (C j) < value v j (B j) ∨
        (value v j (C j) = value v j (B j) ∧ (C j).card < (B j).card)) :=
  h.earlier_loss hc (Or.inl hbetter)

theorem LexSelected.selected (h : LexSelected v rank B) {d : I}
    (hlast : ∀ i, rank i ≤ rank d) : Selected v d B := by
  have hw (i) (T : Finset G) (hstep : SameOrBetter v i (B i) T) :
      ¬ Better v i T (B i) := by
    intro hrev
    rcases hstep with he | himp
    · rw [he] at hrev
      exact Better.irrefl _ _ _ hrev
    · exact Better.irrefl _ _ _ (himp.trans hrev)
  refine ⟨h.toAdmissible,?_,?_⟩
  · rintro C hc hweak ⟨i,_,hbetter⟩
    obtain ⟨j,hj,hlose⟩ := h.earlier_loss hc hbetter
    exact hw j _ (hweak j (fun e => (not_lt_of_ge (hlast i)) (e ▸ hj))) hlose
  · rintro C hc hweak ⟨i,hbetter⟩
    obtain ⟨j,_,hlose⟩ := h.earlier_loss hc hbetter
    exact hw j _ (hweak j) hlose

variable [Fintype I]

theorem exists_lexSelected (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (hcard : Fintype.card I ≤ Fintype.card G) (hr : Function.Injective rank) :
    ∃ B, LexSelected v rank B := by
  classical
  obtain ⟨B,ha,hp⟩ := exists_priorityMax rank hr (fun C i => rowScore v i (C i))
    (Admissible v) (singleton_seed v hv hcard)
  exact ⟨B,ha,hr,hp⟩

theorem sub_core {j : I} (hj : j ∈ active B) : B j ⊆ core B :=
  fun _ hg => mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j,hj,hg⟩))

theorem Admissible.bare (h : Admissible v B) (j : I) (hj : j ∉ active B) :
    ∃ g, g ∉ core B ∧ B j = {g} := by
  obtain ⟨g,hg⟩ := card_eq_one.mp (h.bare_of_not_active hj)
  have hm : g ∈ B j := by rw [hg]; exact mem_singleton_self _
  refine ⟨g,?_,hg⟩
  intro hc
  rcases mem_union.mp hc with hf | ha
  · exact mem_free.mp hf j hm
  · obtain ⟨k,hk,hkg⟩ := mem_biUnion.mp ha
    exact hj (h.unique k j _ hkg hm ▸ hk)

theorem outside (B : I → Finset G) (g : G) (hg : g ∉ core B) :
    ∃ i, g ∈ B i := by
  by_contra hn
  exact hg (mem_union.mpr (Or.inl (mem_free.mpr (fun i h => hn ⟨i,h⟩))))

theorem Selected.paidFour {d : I} (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    (hs : Shape2222 B) : PaidFour v (core B) (active B) B :=
  ⟨hs.1,fun i hi => ⟨hs.2 i hi,sub_core hi⟩,h.toAdmissible.bare,
    outside B,h.unique,h.core_paid hv⟩

theorem Selected.paidThree {d : I} (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    (hs : Shape322 B) : PaidThree v (core B) (active B) B := by
  refine ⟨hs.1,fun i hi => ⟨mem_active.mp hi,sub_core hi⟩,h.toAdmissible.bare,
    outside B,h.unique,h.core_paid hv,?_⟩
  intro inst
  have he : inst = gDec := Subsingleton.elim _ _
  subst inst
  exact h.efx

/-- Initial 322, with all comparisons made on the same labelled map. -/
structure Initial322 (v : I → G → ℝ) (rank : I → ℕ) (B : I → Finset G)
    : Prop extends LexSelected v rank B where
  three : PaidThree v (core B) (active B) B
  shape : Shape322 B
  eight : (core B).card = 8
  lone : (free B).card = 1

theorem entrance [Nonempty I] (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5) (hr : Function.Injective rank) :
    (∃ a : OwnerMap I G, IsEFX v a) ∨
    (∃ C P B, PaidFour v C P B) ∨ ∃ B, Initial322 v rank B := by
  obtain ⟨B,h⟩ := exists_lexSelected v hv (by omega) hr
  obtain ⟨d,_,hd⟩ := exists_max_image univ rank univ_nonempty
  have hs := h.selected (d := d) (fun i => hd i (mem_univ _))
  rcases hs.frontier hv hex with hc | ⟨hf,h3 | h4⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inr ⟨B,h,hs.paidThree hv h3,h3,by rw [h.toAdmissible.core_card hex,h3.1],hf⟩)
  · exact Or.inr (Or.inl ⟨_,_,B,hs.paidFour hv h4⟩)

theorem Initial322.spare (h : Initial322 v rank B) :
    ∃ x ∈ core B, (∀ i, x ∉ B i) ∧ ∀ g, g ≠ x → ∃ i, g ∈ B i := by
  obtain ⟨x,hx⟩ := card_eq_one.mp h.lone
  have hxf : x ∈ free B := by rw [hx]; exact mem_singleton_self _
  refine ⟨x,mem_union.mpr (Or.inl hxf),mem_free.mp hxf,?_⟩
  intro g hg
  by_contra hn
  have hgf : g ∈ free B := mem_free.mpr (fun i hi => hn ⟨i,hi⟩)
  rw [hx,mem_singleton] at hgf
  exact hg hgf

open EFXNPlusFive.PaidFour in
theorem Initial322.rank_split [DecidableEq I] (h : Initial322 v rank B)
    (hv : ∀ i g, 0 ≤ v i g)
    (hfail : ¬∃ a : OwnerMap I G, IsEFX v a)
    (hnoFour : ¬∃ C' P' B', PaidFour v C' P' B')
    (f : I → G) (hf : ∀ i, f i ∈ core B) :
    RankSplit.ThreeEntrance (eligible v (core B)) f univ (univ \ core B) ∨
      (univ.image f).card = 1 ∨
      (∃ D ⊂ univ, (D.image f).card = 1 ∧ D.card = (D.biUnion (eligible v (core B))).card + 2) ∨
      RankSplit.TwoFlexible (eligible v (core B)) f univ (univ \ core B) := by
  obtain ⟨x,hx,hfree,hmode⟩ := h.spare
  exact h.three.entry_rank_split hv hfail hnoFour hx hfree (Or.inl hmode) f hf

theorem Initial322.top (h : Initial322 v rank B) :
    ∃ f : I → G, (∀ i, f i ∈ core B) ∧ ∀ i g, g ∈ core B → v i g ≤ v i (f i) := by
  have hne : (core B).Nonempty := card_pos.mp (by rw [h.eight]; omega)
  choose f hf hm using fun i => exists_max_image (core B) (v i) hne
  exact ⟨f,hf,hm⟩

#print axioms LexSelected.earlier_loss
#print axioms entrance
#print axioms Initial322.rank_split
end EFXNPlusFive.Early
