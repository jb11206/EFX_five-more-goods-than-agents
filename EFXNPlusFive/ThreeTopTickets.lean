import EFXNPlusFive.ThreeTopPartition
import EFXNPlusFive.TwoTicketProtection

/-!
# The original pure seats in the distinct-ticket cut

The preliminary optimisation fixes every designated packet pointwise.
The only acyclicity used for exterior path exchanges is that among pure
seats. Neither the whole active graph nor a reoptimised cap is needed.
-/

namespace EFXNPlusFive.ThreeTop
open Finset PaidFour TwoFlexibleReduction

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C A B Q : Finset G} {P Z : Finset I}
  {f b : I → G} {seed W : I → Finset G} {i r : I} {cap : I → ℝ}

/-- Only strict whole-packet edges with both endpoints pure. -/
def PureEdge (v : I → G → ℝ) (P : Finset I) (W : I → Finset G) (i j : I) : Prop :=
  i ∉ P ∧ j ∉ P ∧ edge v W i j

/-- Obtain a single acyclic pure seating before any capped choice. -/
theorem Frame.clear_seed (w : Frame v C P f seed) :
    ∃ W, Frame v C P f W ∧ (∀ k ∈ P, W k = seed k) ∧ Quartet.Clear (PureEdge v P W) := by
  classical
  let F := univ.filter (fun W : I → Finset G =>
    PaidThree v C P W ∧ ∀ k ∈ P, W k = seed k)
  have hne : F.Nonempty := ⟨seed,mem_filter.mpr ⟨mem_univ _,w.paid,fun _ _ => rfl⟩⟩
  obtain ⟨W,hw,hmax⟩ := exists_max_image F (fun W => ∑ k, value v k (W k)) hne
  obtain ⟨u,hfix⟩ := (mem_filter.mp hw).2
  have hp : ∀ k ∈ P, (W k).card = 2 := fun k hk => by rw [hfix k hk,w.pair k hk]
  refine ⟨W,⟨w.nn,w.eight,u,hp,w.mark,w.top,w.inj,w.proper⟩,hfix,?_⟩
  apply Quartet.clear_of_no_rotation
  intro σ hσ hstrict
  have hgain (k : I) : value v k (W k) ≤ value v k (W (σ k)) := by
    rcases hσ k with he | he
    · rw [he]
    exact le_of_lt he.2.2
  have hperm (k : I) : σ k ∈ P ↔ k ∈ P := by
    rcases hσ k with he | he
    · rw [he]
    simp [he.1,he.2.1]
  have hfixed (k : I) (hk : k ∈ P) : W (σ k) = seed k := by
    rw [(hσ k).resolve_right (fun h => h.1 hk),hfix k hk]
  have hm := hmax (fun k => W (σ k)) (mem_filter.mpr
    ⟨mem_univ _,u.reseat σ hperm hgain,hfixed⟩)
  obtain ⟨k,hk⟩ := hstrict
  exact hm.not_gt (sum_lt_sum (fun j _ => hgain j) ⟨k,mem_univ _,hk.2.2⟩)

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem pure_clear_restrict (clr : Quartet.Clear (PureEdge v P seed))
    (h : ∀ k ∉ Z, k ≠ i → k ∉ P) : Quartet.Clear (ExteriorEdge v seed Z i) := by
  intro S hs
  obtain ⟨k,hk,hn⟩ := clr S hs
  exact ⟨k,hk,fun j hj e => hn _ hj ⟨h _ e.1.1 e.1.2,h _ e.2.1.1 e.2.1.2,e.2.2⟩⟩

/-- The actual unpadded labels of all rows before the cut at i.
This list does not depend on i or Z. -/
structure Labels (v : I → G → ℝ) (C : Finset G) (P : Finset I)
    (f : I → G) (seed : I → Finset G) (b : I → G) : Prop where
  marked : ∀ k ∈ P, b k = f k
  pure : ∀ k ∉ P, b k ∉ C ∧ seed k = {b k}
  payment : ∀ k g, g ∈ C → v k g ≤ v k (b k)
  distinct : Function.Injective b

theorem Frame.labels (w : Frame v C P f seed) : ∃ b, Labels v C P f seed b := by
  classical
  let b (k : I) := if hk : k ∈ P then f k else (w.paid.bare k hk).choose
  have hmark (k : I) (hk : k ∈ P) : b k = f k := by simp [b,hk]
  have hpure (k : I) (hk : k ∉ P) : b k ∉ C ∧ seed k = {b k} := by
    simp only [b,dite_eq_right hk]
    exact (w.paid.bare k hk).choose_spec
  refine ⟨b,hmark,hpure,?_,?_⟩
  · intro k g hg
    by_cases hk : k ∈ P
    · rw [hmark k hk]
      exact w.top k g hg
    simpa [(hpure _ hk).2,value] using w.paid.paid k g hg
  · intro a d he
    by_cases ha : a ∈ P
    · rw [hmark a ha] at he
      by_cases hd : d ∈ P
      · rw [hmark d hd] at he
        exact w.inj ha hd he
      exact False.elim ((hpure _ hd).1 (he ▸ w.mark a))
    by_cases hd : d ∈ P
    · rw [hmark d hd] at he
      exact False.elim ((hpure _ ha).1 (he.symm ▸ w.mark d))
    exact w.paid.unique a d (b a) (by rw [(hpure _ ha).2]; exact mem_singleton_self _)
      (by rw [(hpure _ hd).2,mem_singleton]; exact he)

theorem Frame.cut (w : Frame v C P f seed) (l : Labels v C P f seed b)
    (u : Located v C P f seed i Z) :
    Cut v C (C \ (P.erase i).image f) seed Z (P.erase i) i b := by
  have hp (k : I) (hk : k ∉ Z) (hki : k ≠ i) : k ∉ P :=
    fun he => hki (u.out_only he hk)
  have hsub : P.erase i ⊆ Z := by rw [← u.active]; exact inter_subset_left
  refine ⟨⟨sdiff_subset,by rw [card_erase_of_mem u.member,w.paid.three],
    notMem_erase _ _,?_,fun _ _ _ _ he => l.distinct he,?_,fun k _ => l.payment k⟩,
    u.out,hsub,fun k hk hki => (l.pure k (hp k hk hki)).2,?_⟩
  · intro g
    constructor
    · intro hn
      by_cases hg : g ∈ C
      · have him : g ∈ (P.erase i).image f := by_contra fun h => hn (mem_sdiff.mpr ⟨hg,h⟩)
        obtain ⟨k,hk,rfl⟩ := mem_image.mp him
        exact ⟨k,(mem_erase.mp hk).1,l.marked k (mem_of_mem_erase hk)⟩
      obtain ⟨k,hk⟩ := w.paid.outside g hg
      have hn : k ∉ P := fun h => hg ((w.paid.active k h).2 hk)
      rw [(l.pure k hn).2,mem_singleton] at hk
      exact ⟨k,fun h => hn (h.symm ▸ u.member),hk.symm⟩
    · rintro ⟨k,hk,rfl⟩ hg
      by_cases h : k ∈ P
      · exact (mem_sdiff.mp hg).2 (mem_image.mpr ⟨k,mem_erase.mpr ⟨hk,h⟩,(l.marked k h).symm⟩)
      exact (l.pure k h).1 (mem_sdiff.mp hg).1
  · intro k hki
    by_cases hk : k ∈ P
    · rw [l.marked k hk]
      exact iff_of_true (w.mark _) (mem_erase.mpr ⟨hki,hk⟩)
    exact iff_of_false (l.pure k hk).1 (fun h => hk (mem_of_mem_erase h))
  · intro k hk j hj hji
    have hy := l.pure _ (hp j hj hji)
    exact u.reject w.paid hj (by rw [hy.2]; exact mem_singleton_self _) hy.1 hk

/-- Hypotheses shared by all three independent choices. -/
structure Equipped (v : I → G → ℝ) (C : Finset G) (P : Finset I)
    (f : I → G) (seed : I → Finset G) (b : I → G) : Prop extends Frame v C P f seed where
  seats : Labels v C P f seed b
  clear : Quartet.Clear (PureEdge v P seed)
  no : ¬∃ a : OwnerMap I G, IsEFX v a
  no4 : ¬∃ D P' X, PaidFour v D P' X

theorem Frame.equip (w : Frame v C P f seed)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∃ W b, Equipped v C P f W b ∧ ∀ k ∈ P, W k = seed k := by
  obtain ⟨W,h,hfix,hclr⟩ := w.clear_seed
  obtain ⟨b,hb⟩ := h.labels
  exact ⟨W,b,⟨h,hb,hclr,no,no4⟩,hfix⟩

theorem Frame.six (w : Frame v C P f seed) (hi : i ∈ P) :
    (C \ (P.erase i).image f).card = 6 ∧ f i ∈ C \ (P.erase i).image f := by
  have hsub : (P.erase i).image f ⊆ C := image_subset_iff.mpr (fun k _ => w.mark k)
  have hinj : Set.InjOn f (↑(P.erase i) : Set I) := fun _ ha _ hd =>
    w.inj (mem_of_mem_erase ha) (mem_of_mem_erase hd)
  refine ⟨by rw [card_sdiff_of_subset hsub,card_image_of_injOn hinj,
    card_erase_of_mem hi,w.eight,w.paid.three],mem_sdiff.mpr ⟨w.mark i,?_⟩⟩
  intro him
  obtain ⟨k,hk,he⟩ := mem_image.mp him
  exact (mem_erase.mp hk).1 (w.inj (mem_of_mem_erase hk) hi he)

/-- A provisional packet containing the actual exterior row's own
favourite suffices, without assuming the active seed acyclic. -/
theorem Equipped.moves (e : Equipped v C P f seed b) (u : Located v C P f seed i Z)
    (hr : r ∉ Z) (hri : r ≠ i) :
    ∃ d, Move v C (C \ (P.erase i).image f) seed (P.erase i) i r b d := by
  obtain ⟨h6,hfi⟩ := e.toFrame.six u.member
  obtain ⟨x,hx,hne⟩ := exists_mem_ne (show 1 < (C \ (P.erase i).image f).card by omega) (f i)
  have hc := e.toFrame.cut e.seats u
  have hclr := pure_clear_restrict e.clear
    (fun k hk hki hp => hki (u.out_only hp hk))
  apply hc.move_provisional e.nn h6 e.no4 hclr
    (show ({x,f i} : Finset G) ⊆ C \ (P.erase i).image f by
      exact insert_subset hx (singleton_subset_iff.mpr hfi)) (by simp [hne]) _ hr hri
  intro g hg
  exact (e.top i g hg).trans (single_le_sum (fun t _ => e.nn i t) (by simp))

theorem Equipped.protect_pair (e : Equipped v C P f seed b) (u : Located v C P f seed i Z)
    (hq : Q ⊆ C \ (P.erase i).image f) (hs : Q.card = 2)
    (hr : r ∉ Z) (hri : r ≠ i) : value v r Q ≤ v r (b r) :=
  (e.toFrame.cut e.seats u).protect_pair e.nn (e.toFrame.six u.member).1
    e.no4 (fun h => e.moves u h) hq hs hr hri

theorem Equipped.protect_triple (e : Equipped v C P f seed b)
    (u : Located v C P f seed i Z)
    (hq : Q ⊆ C \ (P.erase i).image f) (hs : Q.card = 3)
    (guard : ∀ j ∈ Z, ∀ g ∈ Q, value v j (Q.erase g) ≤ v j (f j))
    (hr : r ∉ Z) (hri : r ≠ i) : value v r Q ≤ v r (b r) :=
  (e.toFrame.cut e.seats u).protect_triple e.nn (e.toFrame.six u.member).1
    e.no e.no4 (fun h => e.moves u h) hq hs
    (fun j hj g hg => (guard j hj g hg).trans (e.seats.payment j _ (e.mark j))) hr hri

theorem Equipped.blocked_pure (e : Equipped v C P f seed b)
    (blk : Blocked v C f W Z A B) (hr : r ∉ Z) (hp : r ∉ P) :
    value v r A ≤ value v r (seed r) ∧ value v r B ≤ value v r (seed r) := by
  obtain ⟨j,u,hpart⟩ := e.toFrame.locate blk
  have hne : r ≠ j := fun he => hp (he.symm ▸ u.member)
  have ha : A ⊆ C \ (P.erase j).image f := by rw [← hpart]; exact subset_union_left
  have hb : B ⊆ C \ (P.erase j).image f := by rw [← hpart]; exact subset_union_right
  rw [(e.seats.pure _ hp).2]
  simp only [value,sum_singleton]
  exact ⟨e.protect_triple u ha blk.left.1
    (fun k hk g _ => (value_mono_of_nonnegative v e.nn k (erase_subset g A)).trans
      (blk.low _ hk).1.le) hr hne,
    e.protect_triple u hb blk.right.1
    (fun k hk g _ => (value_mono_of_nonnegative v e.nn k (erase_subset g B)).trans
      (blk.low _ hk).2.le) hr hne⟩

end EFXNPlusFive.ThreeTop
