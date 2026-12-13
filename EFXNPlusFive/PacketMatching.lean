import EFXNPlusFive.BasicCases
import EFXNPlusFive.Matching
import EFXNPlusFive.VacantMenu

/-!
# Rematching a menu with a single missing packet

The right vertices are the original row indices, not the prices of
packets. A legal receipt covers each active atom and every actual
one-good deletion of the designated missing packet.
-/

namespace EFXNPlusFive.VacantMenu

open Finset Matching

variable {I G : Type*} [DecidableEq G]
  {v : I → G → ℝ} {C W : Finset G} {s : I} {B : I → Finset G}

/-- Threshold for a packet assignment, without a maximising-good choice. -/
def Covers (v : I → G → ℝ) (C W : Finset G) (i : I) (R : Finset G) : Prop :=
  (∀ x ∈ C, v i x ≤ value v i R) ∧
    ∀ g ∈ W, value v i (W.erase g) ≤ value v i R

/-- Receipt with every exposed head covered by the same threshold. -/
def Safe (v : I → G → ℝ) (C W : Finset G) (i : I) (R : Finset G) : Prop :=
  Covers v C W i R ∧ ∀ j D, Covers v C W j D →
    ∀ g ∈ R, value v j (R.erase g) ≤ value v j D

/-- A labelled assignment of exactly L to the rows in X. -/
def Filled (v : I → G → ℝ) (C W : Finset G) (X : Finset I) (L : Finset G) : Prop :=
  ∃ D : ↥X → Finset G,
    (∀ i, Safe v C W i.1 (D i)) ∧
    (∀ g, g ∈ L ↔ ∃ i, g ∈ D i) ∧
    ∀ i j g, g ∈ D i → g ∈ D j → i = j

theorem safe_singleton (hv : ∀ i x, 0 ≤ v i x) {i : I} {x : G}
    (h : Covers v C W i {x}) : Safe v C W i {x} := by
  refine ⟨h, ?_⟩
  intro j D _ g hg
  obtain rfl := mem_singleton.mp hg
  simpa [value] using value_nonnegative v hv j D

theorem safe_pair {i : I} {R : Finset G}
    (h : Covers v C W i R) (hc : R.card = 2)
    (ha : ∀ j D, Covers v C W j D → ∀ x ∈ R, v j x ≤ value v j D) :
    Safe v C W i R := by
  refine ⟨h,?_⟩
  intro j D hd g hg
  have h1 : (R.erase g).card = 1 := by rw [card_erase_of_mem hg,hc]
  obtain ⟨x,hx⟩ := card_eq_one.mp h1
  have hxr : x ∈ R := mem_of_mem_erase (by rw [hx]; exact mem_singleton_self _)
  simpa [hx,value] using ha j D hd x hxr

theorem Covers.pair_atom {i : I} {D : Finset G}
    (h : Covers v C W i D) (hc : W.card = 2) {x : G} (hx : x ∈ W) :
    v i x ≤ value v i D := by
  have h1 : (W.erase x).card = 1 := by rw [card_erase_of_mem hx,hc]
  obtain ⟨y,hy⟩ := card_eq_one.mp h1
  obtain ⟨_,hyw⟩ := mem_erase.mp (show y ∈ W.erase x by rw [hy]; exact mem_singleton_self _)
  have hxy : W.erase y = {x} := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨hzy,hzw⟩ := mem_erase.mp hz
      by_contra hn
      exact hzy (mem_singleton.mp (show z ∈ ({y} : Finset G) by
        rw [← hy]; exact mem_erase.mpr ⟨fun hzx => hn (mem_singleton.mpr hzx),hzw⟩))
    · rw [card_singleton,card_erase_of_mem hyw,hc]
  simpa [hxy,value] using h.2 y hyw

theorem slot_safe (a : VacantMenu v C s B) (hv : ∀ i x, 0 ≤ v i x) {i j : I}
    (h : Covers v C (B s) i (B j)) : Safe v C (B s) i (B j) := by
  by_cases hj : j = s
  · subst j
    exact ⟨h,fun _ _ hc => hc.2⟩
  rcases a.ordinary j hj with ⟨hc,hs⟩ | ⟨x,_,hx⟩
  · exact safe_pair h hc fun _ _ hd x hx => hd.1 x (hs hx)
  · rw [hx] at h ⊢
    exact safe_singleton hv h

section Matching

variable [Fintype I] [DecidableEq I] {X R Z : Finset I}

/-- Eligibility graph on physical packet indices. -/
noncomputable def slots (v : I → G → ℝ) (C : Finset G) (s : I)
    (B : I → Finset G) (i : I) : Finset I := by
  classical
  exact univ.filter fun j => Covers v C (B s) i (B j)

omit [DecidableEq I] in
@[simp] theorem mem_slots (i j : I) :
    j ∈ slots v C s B i ↔ Covers v C (B s) i (B j) := by
  classical
  simp [slots]

theorem filled_of_seats (a : VacantMenu v C s B) (hv : ∀ i x, 0 ≤ v i x)
    (h : Seats (slots v C s B) X R) : Filled v C (B s) X (R.biUnion B) := by
  obtain ⟨f,hf,he,rfl⟩ := h
  refine ⟨fun i => B (f i), fun i => a.slot_safe hv ((mem_slots _ _).mp (he i)),?_,?_⟩
  · intro g
    constructor
    · intro hg
      obtain ⟨j,hj,hjg⟩ := mem_biUnion.mp hg
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact ⟨i,hjg⟩
    · rintro ⟨i,hi⟩
      exact mem_biUnion.mpr ⟨f i,mem_image_of_mem _ (mem_attach _ _),hi⟩
  · intro i j g hi hj
    exact hf (a.unique _ _ _ hi hj)

/-- Join two disjoint allocations of the complementary original index sets. -/
theorem join [Fintype G] (a : VacantMenu v C s B)
    (hin : Filled v C (B s) X (R.biUnion B))
    (hout : Filled v C (B s) (univ \ X) ((univ \ R).biUnion B)) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  obtain ⟨A,ha,hac,hau⟩ := hin
  obtain ⟨D,hd,hdc,hdu⟩ := hout
  let E : I → Finset G := fun i => if hi : i ∈ X then A ⟨i,hi⟩
    else D ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  have hA (i : ↥X) : E i.1 = A i := by simp [E,i.2]
  have hD (i : ↥(univ \ X)) : E i.1 = D i := by simp [E,(mem_sdiff.mp i.2).2]
  have dis (i : ↥X) (j : ↥(univ \ X)) (g : G) (hi : g ∈ A i) (hj : g ∈ D j) :
      False := by
    obtain ⟨x,hx,hxi⟩ := mem_biUnion.mp ((hac _).mpr ⟨i,hi⟩)
    obtain ⟨y,hy,hyj⟩ := mem_biUnion.mp ((hdc _).mpr ⟨j,hj⟩)
    exact (mem_sdiff.mp hy).2 ((a.unique x y g hxi hyj) ▸ hx)
  have he (i : I) : Safe v C (B s) i (E i) := by
    unfold E
    split
    · exact ha _
    · exact hd _
  apply exists_efx_of_bundles v E
  · intro g
    obtain ⟨i,hi⟩ := a.cover g
    by_cases hir : i ∈ R
    · obtain ⟨j,hj⟩ := (hac g).mp (mem_biUnion.mpr ⟨i,hir,hi⟩)
      exact ⟨j.1,(hA j).symm ▸ hj⟩
    · obtain ⟨j,hj⟩ := (hdc g).mp
        (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hir⟩,hi⟩)
      exact ⟨j.1,(hD j).symm ▸ hj⟩
  · intro i j g hi hj
    unfold E at hi hj
    split at hi <;> split at hj
    · exact congrArg Subtype.val (hau _ _ g hi hj)
    · exact (dis _ _ g hi hj).elim
    · exact (dis _ _ g hj hi).elim
    · exact congrArg Subtype.val (hdu _ _ g hi hj)
  · intro i j g hg
    exact (he j).2 i _ (he i).1 g hg

theorem original_matching (a : VacantMenu v C s B) :
    Seats (slots v C s B) (univ.erase s) (univ.erase s) := by
  refine ⟨Subtype.val, Subtype.val_injective,?_,?_⟩
  · intro i
    have hn := (mem_erase.mp i.2).1
    exact (mem_slots _ _).mpr ⟨a.paid _ hn,a.heads _ hn⟩
  · simp

/-- Failure side of the alternating search. The packet indices left in
Z are exactly those of its occupied rows; any other right index can be
released by a rematching of the exterior. -/
structure ClosedSide (v : I → G → ℝ) (C : Finset G) (s : I) (B : I → Finset G)
    (Z : Finset I) : Prop where
  proper : Z ⊂ univ
  hole : s ∈ Z
  reject : ∀ i ∈ Z, ∀ j, (∀ g ∈ C, v i g ≤ value v i (B j)) → j ∈ Z.erase s
  release : ∀ e, e ∉ Z.erase s →
    Seats (slots v C s B) (univ \ Z) ((univ \ Z.erase s).erase e)

theorem ClosedSide.covers (h : ClosedSide v C s B Z) (hv : ∀ i g, 0 ≤ v i g)
    {i : I} (hi : i ∈ Z) {R : Finset G} (hr : ∀ g ∈ C, v i g ≤ value v i R) :
    Covers v C (B s) i R := by
  have hsp : ¬ ∀ g ∈ C, v i g ≤ value v i (B s) :=
    fun hh => notMem_erase _ _ (h.reject _ hi s hh)
  push Not at hsp
  obtain ⟨x,hx,hgt⟩ := hsp
  exact ⟨hr,fun g _ => (value_mono_of_nonnegative v hv i (erase_subset g (B s))).trans
    (hgt.le.trans (hr _ hx))⟩

/-- A failed full packet assignment yields a proper cut, with the
original vacancy still on the closed side. -/
theorem exists_closedSide [Fintype G] (a : VacantMenu v C s B)
    (hv : ∀ i g, 0 ≤ v i g) (no : ¬ ∃ f : OwnerMap I G, IsEFX v f) :
    ∃ Z, ClosedSide v C s B Z := by
  have hfail : ¬ Seats (slots v C s B) univ univ := by
    intro h
    obtain ⟨A,ha,hac,hau⟩ := a.filled_of_seats hv h
    apply no
    apply exists_efx_of_bundles v (fun i => A ⟨i,mem_univ i⟩)
    · intro g
      obtain ⟨i,hi⟩ := a.cover g
      obtain ⟨j,hj⟩ := (hac g).mp (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
      exact ⟨j.1,hj⟩
    · intro i j g hi hj
      exact congrArg Subtype.val (hau _ _ g hi hj)
    · intro i j g hg
      exact (ha ⟨j,mem_univ j⟩).2 i _ (ha ⟨i,mem_univ i⟩).1 g hg
  obtain ⟨Z,hz,hs,hout,hcard,_,hrel⟩ := vacancy_cut (mem_univ s) (mem_univ s)
    (subset_univ _) a.original_matching hfail
  have heq : Z.erase s = Z.biUnion (slots v C s B) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨hne,hiz⟩ := mem_erase.mp hi
      exact mem_biUnion.mpr ⟨i,hiz,(mem_slots _ _).mpr ⟨a.paid i hne,a.heads i hne⟩⟩
    · have := card_erase_add_one hs
      omega
  have hrej (i : I) (hi : i ∈ Z) (j : I) (hj : ∀ g ∈ C, v i g ≤ value v i (B j)) :
      j ∈ Z.erase s := by
    rw [heq]
    have hsp : ¬ ∀ g ∈ C, v i g ≤ value v i (B s) := by
      intro he
      exact hout (mem_biUnion.mpr ⟨i,hi,(mem_slots _ _).mpr
        ⟨he,fun g _ => value_mono_of_nonnegative v hv _ (erase_subset g _)⟩⟩)
    push Not at hsp
    obtain ⟨x,hx,hgt⟩ := hsp
    exact mem_biUnion.mpr ⟨i,hi,(mem_slots _ _).mpr
      ⟨hj,fun g _ => (value_mono_of_nonnegative v hv _ (erase_subset g _)).trans
        (hgt.le.trans (hj x hx))⟩⟩
  refine ⟨Z,⟨hz,?_⟩,hs,hrej,?_⟩
  · intro hall
    obtain ⟨i,hi⟩ := a.witness
    exact notMem_erase _ _ (hrej i (hall (mem_univ _)) s hi)
  · intro e he
    rw [heq] at he ⊢
    exact hrel e (mem_sdiff.mpr ⟨mem_univ _,he⟩)

end Matching

end EFXNPlusFive.VacantMenu
