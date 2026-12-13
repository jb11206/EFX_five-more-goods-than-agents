import EFXNPlusFive.OneSideTerminal

/-!
# The loose low triple, with one prescribed good vacancy

For the application of [1431] in [1432], t is the only old active row
of type k, and its active floor buys every low pair. Other rows may
have low pairs above that floor. No hypothesis about a preferred
ordering of the pure labels or about the source cone is needed.

Here the old map pays the active atoms and all low pairs. A tray has
one body on each row including t, but does not prescribe the price
of the loose body at t. The objective is the sum off t.
-/
namespace EFXNPlusFive.OneSide.Loose
open Finset Early

variable {I G : Type*} {v : I → G → ℝ} {C D X Y : Finset G} {h k z : G}
    {P : Finset I} {W B : I → Finset G} {t a : I} [DecidableEq G]

def Piece (C : Finset G) (h k : G) (X : Finset G) : Prop :=
  Bare C X ∨ Marked C h k X ∨ (X ⊆ C \ {h,k} ∧ X.card = 3)

structure Tray (v : I → G → ℝ) (C : Finset G) (h k : G) (t : I)
    (W B : I → Finset G) (z : G) : Prop where
  spare : z ∈ C \ {h,k}
  free : ∀ i, z ∉ B i
  cover : ∀ x, x ≠ z → ∃ i, x ∈ B i
  unique : ∀ i j x, x ∈ B i → x ∈ B j → i = j
  shape : ∀ i, Piece C h k (B i)
  one : ∀ i j, (B i).card = 3 → (B j).card = 3 → i = j
  keep : ∀ i, i ≠ t → value v i (W i) ≤ value v i (B i)
  witness : ∃ i, value v i (W i) ≤ value v i (insert z (B t))

structure Seed (v : I → G → ℝ) (C : Finset G) (h k : G) (t : I)
    (P : Finset I) (W : I → Finset G) : Prop where
  nn : ∀ i x, 0 ≤ v i x
  paid : PaidThree v C P W
  low : ∀ i, ∀ D ⊆ C \ {h,k}, D.card = 2 → value v i D ≤ value v i (W i)
  start : ∃ z, Tray v C h k t W W z
  centre : h ∈ C ∧ k ∈ C ∧ h ≠ k
  cheap : ∀ D ⊆ C \ {h,k}, D.card = 2 → value v t D ≤ v t k
  minor : ∀ x ∈ C, v t x ≤ v t k
  major : ∀ i ∈ P, i ≠ t → ∀ x ∈ C, v i x ≤ v i h

theorem Piece.ne (b : Piece C h k X) : X.Nonempty := by
  rcases b with ⟨x,_,rfl⟩ | ⟨_,hc,_⟩ | ⟨_,hc⟩
  · exact singleton_nonempty _
  · exact card_pos.mp (by omega)
  · exact card_pos.mp (by omega)

/-- At any old price all heads are covered, not just those of a
particular initial triple. -/
theorem Piece.at_old (b : Piece C h k X) (w : Seed v C h k t P W)
    (i : I) : Covers v i (W i) X := by
  rcases b with ⟨x,_,rfl⟩ | ⟨hs,hc,_⟩ | ⟨hs,hc⟩
  · exact covers_of_bare w.nn i _ (card_singleton _)
  · exact covers_of_atoms w.nn hc.le (fun g hg => w.paid.paid i g (hs hg))
  · intro x hx
    exact w.low i _ ((erase_subset _ _).trans hs) (by rw [card_erase_of_mem hx,hc])

/-- At the designated vacancy the old bill on all unexpanded bodies
drops to just the atom k. -/
theorem Piece.at_hole (b : Piece C h k X) (w : Seed v C h k t P W)
    (hp : v t k ≤ value v t Y) : Covers v t Y X := by
  rcases b with ⟨x,_,rfl⟩ | ⟨hs,hc,_⟩ | ⟨hs,hc⟩
  · exact covers_of_bare w.nn t _ (card_singleton _)
  · exact covers_of_atoms w.nn hc.le (fun g hg => (w.minor _ (hs hg)).trans hp)
  · intro x hx
    exact (w.cheap _ ((erase_subset _ _).trans hs) (by rw [card_erase_of_mem hx,hc])).trans hp

variable [Fintype I] [DecidableEq I]

def Best (v : I → G → ℝ) (C : Finset G) (h k : G) (t : I)
    (W B : I → Finset G) : Prop :=
  ∀ Q z, Tray v C h k t W Q z →
    (∑ i ∈ univ.erase t, value v i (Q i)) ≤ ∑ i ∈ univ.erase t, value v i (B i)

theorem Seed.best [Fintype G] (w : Seed v C h k t P W) :
    ∃ B z, Tray v C h k t W B z ∧ Best v C h k t W B := by
  classical
  let F := univ.filter (fun B => ∃ z, Tray v C h k t W B z)
  have hne : F.Nonempty := ⟨W,mem_filter.mpr ⟨mem_univ _,w.start⟩⟩
  obtain ⟨B,hb,hmax⟩ := exists_max_image F (fun B => ∑ i ∈ univ.erase t, value v i (B i)) hne
  obtain ⟨z,hz⟩ := (mem_filter.mp hb).2
  exact ⟨B,z,hz,fun Q z hu => hmax Q (mem_filter.mpr ⟨mem_univ _,z,hu⟩)⟩

namespace Tray
variable (u : Tray v C h k t W B z)
include u

omit [Fintype I] [DecidableEq I] in
theorem sep (hx : X ⊆ insert z (B t)) {i : I} (hi : i ≠ t) : Disjoint X (B i) := by
  apply disjoint_left.mpr
  intro x hxx hxi
  rcases mem_insert.mp (hx hxx) with rfl | hxt
  · exact u.free i hxi
  · exact hi (u.unique i t x hxi hxt)

omit [Fintype I] in
theorem change_unique (hx : X ⊆ insert z (B t)) :
    ∀ i j g, g ∈ change B t X i → g ∈ change B t X j → i = j := by
  intro i j g hi hj
  by_cases hir : i = t <;> by_cases hjr : j = t
  · exact hir.trans hjr.symm
  · rw [hir,change_on] at hi
    rw [change_off hjr] at hj
    exact (disjoint_left.mp (u.sep hx hjr) hi hj).elim
  · rw [hjr,change_on] at hj
    rw [change_off hir] at hi
    exact (disjoint_left.mp (u.sep hx hir) hj hi).elim
  · rw [change_off hir] at hi
    rw [change_off hjr] at hj
    exact u.unique _ _ _ hi hj

omit [Fintype I] [DecidableEq I] in
theorem head_type (w : Seed v C h k t P W) {x : G} (hx : x ∈ insert z (B t))
    (hgt : value v a (W a) < value v a ((insert z (B t)).erase x)) :
    x ∈ C \ {h,k} ∧ Piece C h k ((insert z (B t)).erase x) := by
  by_cases he : x = z
  · subst x; rw [erase_insert (u.free t)]; exact ⟨u.spare,u.shape t⟩
  have hxt := (mem_insert.mp hx).resolve_left he
  let Y := (insert z (B t)).erase x
  have hc : Y.card = (B t).card := by
    unfold Y; rw [card_erase_of_mem hx,card_insert_of_notMem (u.free t)]; omega
  have hs : Y ⊆ insert z (B t) := erase_subset _ _
  have hlow (g) (hg : g ∉ B t) (hgm : g ∈ ({h,k} : Finset G)) : g ∉ Y := by
    intro h
    exact (mem_sdiff.mp u.spare).2 (((mem_insert.mp (hs h)).resolve_right hg) ▸ hgm)
  rcases u.shape t with ⟨g,_,hb⟩ | ⟨hsub,hc2,hm⟩ | ⟨hsub,hc3⟩
  · rw [hb,mem_singleton] at hxt
    subst x
    have hy : Y = {z} := by
      apply Eq.symm
      apply eq_of_subset_of_card_le
      · exact singleton_subset_iff.mpr (mem_erase.mpr ⟨Ne.symm he,mem_insert_self _ _⟩)
      · rw [hc,hb,card_singleton,card_singleton]
    change value v a (W a) < value v a Y at hgt
    rw [hy] at hgt
    have hle := w.paid.paid a z (mem_sdiff.mp u.spare).1
    exact (hle.not_gt (by simpa [value] using hgt)).elim
  · have hyc := hs.trans (insert_subset (mem_sdiff.mp u.spare).1 hsub)
    have h2 := hc.trans hc2
    have hmark : h ∈ Y ∨ k ∈ Y := by
      by_contra! hbad
      have hsub' : Y ⊆ C \ {h,k} := by
        intro g hg
        exact mem_sdiff.mpr ⟨hyc hg,fun hm =>
          (mem_insert.mp hm).elim (fun he => hbad.1 (he ▸ hg))
            (fun he => hbad.2 ((mem_singleton.mp he) ▸ hg))⟩
      exact (w.low a _ hsub' h2).not_gt hgt
    have hxr : x ∉ Y := notMem_erase _ _
    rcases hm with ⟨_,hkn⟩ | ⟨_,hhn⟩
    · have hk := hlow k hkn (by simp)
      have hh := hmark.resolve_right hk
      refine ⟨mem_sdiff.mpr ⟨hsub hxt,?_⟩,Or.inr (Or.inl ⟨hyc,h2,Or.inl ⟨hh,hk⟩⟩)⟩
      intro hm
      exact (mem_insert.mp hm).elim (fun e => hxr (e.symm ▸ hh))
        (fun e => hkn ((mem_singleton.mp e) ▸ hxt))
    · have hh := hlow h hhn (by simp)
      have hk := hmark.resolve_left hh
      refine ⟨mem_sdiff.mpr ⟨hsub hxt,?_⟩,Or.inr (Or.inl ⟨hyc,h2,Or.inr ⟨hk,hh⟩⟩)⟩
      intro hm
      exact (mem_insert.mp hm).elim (fun e => hhn (e ▸ hxt))
        (fun e => hxr ((mem_singleton.mp e).symm ▸ hk))
  · exact ⟨hsub hxt,Or.inr (Or.inr ⟨hs.trans (insert_subset u.spare hsub),hc.trans hc3⟩)⟩

/-- A wanted deletion by an occupied row can always be installed.
The previous body is not discarded: it becomes the new loose one. -/
theorem guard (w : Seed v C h k t P W) (opt : Best v C h k t W B)
    (ha : a ≠ t) : Covers v a (B a) (insert z (B t)) := by
  intro x hx
  by_contra! hgt
  obtain ⟨hxl,hbody⟩ := u.head_type w hx ((u.keep a ha).trans_lt hgt)
  let Y := (insert z (B t)).erase x
  let D := change B t Y
  let σ := Equiv.swap a t
  let Q (j) := D (σ j)
  have hsub : Y ⊆ insert z (B t) := erase_subset _ _
  have hon : D t = Y := change_on
  have hoff (j) (hj : j ≠ t) : D j = B j := change_off hj
  have hqa : Q a = Y := by simp [Q,σ,hon]
  have hqt : Q t = B a := by simp [Q,σ,hoff a ha]
  have hqo (j) (hja : j ≠ a) (hjt : j ≠ t) : Q j = B j := by
    unfold Q; rw [show σ j = j from Equiv.swap_apply_of_ne_of_ne hja hjt,hoff j hjt]
  have hsize (j) : (D j).card = (B j).card := by
    by_cases hj : j = t
    · rw [hj,hon]; unfold Y; rw [card_erase_of_mem hx,card_insert_of_notMem (u.free t)]
      omega
    · rw [hoff j hj]
  have hne (j) : x ∉ D j := by
    by_cases hj : j = t
    · rw [hj,hon]; exact notMem_erase _ _
    · rw [hoff j hj]; exact disjoint_left.mp (u.sep (Subset.refl _) hj) hx
  have hc (g) (hg : g ≠ x) : ∃ j, g ∈ D j := by
    by_cases hm : g ∈ insert z (B t)
    · exact ⟨t,by rw [hon]; exact mem_erase.mpr ⟨hg,hm⟩⟩
    · obtain ⟨j,hj⟩ := u.cover g (fun he => hm (mem_insert.mpr (Or.inl he)))
      have hjt : j ≠ t := fun he => hm (mem_insert_of_mem (he ▸ hj))
      exact ⟨j,by rw [hoff j hjt]; exact hj⟩
  have hb (j) : Piece C h k (D j) := by
    by_cases hj : j = t
    · rw [hj,hon]; exact hbody
    · rw [hoff j hj]; exact u.shape j
  have hQ : Tray v C h k t W Q x := by
    refine ⟨hxl,fun j => hne (σ j),?_,
      fun i j g hi hj => σ.injective (u.change_unique hsub _ _ g hi hj),
      fun i => hb (σ i),?_,?_,?_⟩
    · intro g hg
      obtain ⟨j,hj⟩ := hc g hg
      exact ⟨σ.symm j,by simpa [Q] using hj⟩
    · intro i j hi hj
      apply σ.injective
      apply u.one
      · rw [← hsize]; exact hi
      · rw [← hsize]; exact hj
    · intro i hit
      by_cases hia : i = a
      · rw [hia,hqa]; exact (u.keep a ha).trans hgt.le
      · rw [hqo i hia hit]; exact u.keep i hit
    · refine ⟨a,?_⟩
      rw [hqt]
      exact (u.keep a ha).trans (value_mono_of_nonnegative v w.nn a (subset_insert x (B a)))
  apply (opt Q x hQ).not_gt
  apply sum_lt_sum _ ⟨a,mem_erase.mpr ⟨ha,mem_univ _⟩,by rw [hqa]; exact hgt⟩
  intro j hj
  by_cases hja : j = a
  · rw [hja,hqa]; exact hgt.le
  · rw [hqo j hja (mem_erase.mp hj).1]

end Tray
#print axioms Seed.best
#print axioms Tray.guard
end EFXNPlusFive.OneSide.Loose
