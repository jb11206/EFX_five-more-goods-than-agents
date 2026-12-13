import EFXNPlusFive.Matching
import EFXNPlusFive.Quartet

/-!
# A labelled exchange lemma at two simultaneous price floors

A shelf labels every physical slot by its former owner's index. A sale
permutes only the selected slots. If a replacement has a matching at
a lower floor, and its new packet covers every observer whose floor
is higher, Hall's inequalities lift it to the higher floor. No assumption
about where the returning buyer sits in a comparison path is needed.
-/
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Exchange
open Finset Quartet Matching
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [DecidableEq I]
  {v : I → G → ℝ} {D L : Finset I} {σ τ : Equiv.Perm I}
  {F H : I → ℝ} {A B : I → Finset G} {i j k t : I} {R T : Finset G}

def Within (D : Finset I) (σ : Equiv.Perm I) := ∀ i ∉ D, σ i = i

theorem Within.mem (s : Within D σ) (hi : i ∈ D) : σ i ∈ D := by
  by_contra he
  exact he ((σ.injective (s _ he)).symm ▸ hi)

theorem Within.symm (s : Within D σ) : Within D σ.symm := by
  intro i hi
  exact (σ.symm_apply_eq.mpr (s i hi).symm)

theorem Within.trans (s : Within D σ) (r : Within D τ) : Within D (σ.trans τ) := by
  intro i hi
  simp [s i hi,r i hi]

theorem Within.swap (hi : i ∈ D) (hj : j ∈ D) : Within D (Equiv.swap i j) := by
  intro k hk
  exact Equiv.swap_apply_of_ne_of_ne (fun e => hk (e.symm ▸ hi)) (fun e => hk (e.symm ▸ hj))

def Sold (v : I → G → ℝ) (D : Finset I) (F : I → ℝ) (A : I → Finset G) :=
  ∃ σ : Equiv.Perm I, Within D σ ∧ ∀ i ∈ D, F i ≤ value v i (A (σ i))

theorem Sold.identity (prices : ∀ i ∈ D, F i ≤ value v i (A i)) : Sold v D F A :=
  ⟨Equiv.refl _,fun _ _ => rfl,prices⟩

theorem Sold.mono (s : Sold v D F A)
    (weak : ∀ i ∈ D, H i ≤ F i) : Sold v D H A := by
  obtain ⟨σ,hσ,h⟩ := s
  exact ⟨σ,hσ,fun i hi => (weak i hi).trans (h i hi)⟩

theorem Sold.agree (s : Sold v D F A)
    (eq : ∀ i ∈ D, B i = A i) : Sold v D F B := by
  obtain ⟨σ,hσ,h⟩ := s
  exact ⟨σ,hσ,fun i hi => by rw [eq _ (hσ.mem hi)]; exact h i hi⟩

theorem Sold.permute (s : Sold v D F A) (hτ : Within D τ)
    (eq : ∀ i ∈ D, B (τ i) = A i) : Sold v D F B := by
  obtain ⟨σ,hσ,h⟩ := s
  exact ⟨σ.trans τ,hσ.trans hτ,fun i hi => by
    rw [Equiv.trans_apply,eq _ (hσ.mem hi)]; exact h i hi⟩

def bids (v : I → G → ℝ) (D : Finset I) (F : I → ℝ) (A : I → Finset G) (i : I) :=
  D.filter (fun j => F i ≤ value v i (A j))

@[simp] theorem mem_bids : j ∈ bids v D F A i ↔ j ∈ D ∧ F i ≤ value v i (A j) := by
  simp [bids]

theorem sold_of_hall (hall : HallOn (bids v D F A) D) : Sold v D F A := by
  obtain ⟨f,hf,h⟩ := (hall_iff_matchOn _ _).mp hall
  let g : I → I := fun i => if hi : i ∈ D then f ⟨i,hi⟩ else i
  have within (i : I) (hi : i ∉ D) : g i = i := by simp [g,hi]
  have belongs (i : I) (hi : i ∈ D) : g i ∈ D ∧ F i ≤ value v i (A (g i)) := by
    simpa [g,hi] using mem_bids.mp (h ⟨i,hi⟩)
  have inj : Function.Injective g := by
    intro i j eq
    by_cases id : i ∈ D
    · have jd : j ∈ D := by
        by_contra nd
        exact nd ((eq.trans (within _ nd)) ▸ (belongs _ id).1)
      have eq' : f ⟨i,id⟩ = f ⟨j,jd⟩ := by simpa [g,id,jd] using eq
      exact congrArg Subtype.val (hf eq')
    · by_cases jd : j ∈ D
      · exact (id ((eq.symm.trans (within _ id)) ▸ (belongs _ jd).1)).elim
      simpa [g,id,jd] using eq
  exact ⟨Equiv.ofBijective g ⟨inj,Finite.injective_iff_surjective.mp inj⟩,
    within,fun i hi => (belongs i hi).2⟩

theorem Sold.hall (s : Sold v D F A) : HallOn (bids v D F A) D := by
  obtain ⟨σ,hσ,h⟩ := s
  apply MatchOn.hall
  exact ⟨fun i => σ i,fun _ _ eq => Subtype.ext (σ.injective eq),
    fun i => mem_bids.mpr ⟨hσ.mem i.2,h i i.2⟩⟩

/-- At most one physical slot changes. For any set of rows, either
the low-floor comparison already suffices, or a row with the larger
bill sees the changed slot and all old neighbouring slots are kept. -/
theorem Sold.raise (s : Sold v D F A) (low : Sold v D H B)
    (kd : k ∈ D) (agree : ∀ i ∈ D, i ≠ k → B i = A i)
    (pay : ∀ i ∈ D, H i < F i → F i ≤ value v i (B k)) :
    Sold v D F B := by
  apply sold_of_hall
  intro Y sub
  by_cases many : ∀ i ∈ Y, F i ≤ H i
  · refine le_trans (low.hall Y sub) (card_le_card ?_)
    intro j hj
    obtain ⟨i,iy,ih⟩ := mem_biUnion.mp hj
    obtain ⟨jd,le⟩ := mem_bids.mp ih
    exact mem_biUnion.mpr ⟨i,iy,mem_bids.mpr ⟨jd,(many _ iy).trans le⟩⟩
  push Not at many
  obtain ⟨i,iy,lt⟩ := many
  refine le_trans (s.hall Y sub) (card_le_card ?_)
  intro j hj
  by_cases jk : j = k
  · subst j
    exact mem_biUnion.mpr ⟨i,iy,mem_bids.mpr ⟨kd,pay _ (sub iy) lt⟩⟩
  obtain ⟨a,ay,ah⟩ := mem_biUnion.mp hj
  obtain ⟨jd,le⟩ := mem_bids.mp ah
  exact mem_biUnion.mpr ⟨a,ay,mem_bids.mpr ⟨jd,by rw [agree _ jd jk]; exact le⟩⟩

theorem Sold.exchange (s : Sold v D F A)
    (low : Sold v D H (Function.update A k T)) (kd : k ∈ D)
    (pay : ∀ i ∈ D, H i < F i → F i ≤ value v i T) :
    Sold v D F (Function.update A k T) :=
  s.raise low kd (fun i _ ne => Function.update_of_ne ne _ _)
    (by simpa using pay)

/-- The normal form for absorbing a released label: a current matching
pays that label, the comparison uses the old floor, and the new receipt
contains that physical label. -/
theorem Sold.absorb [DecidableEq G] (nn : ∀ i g, 0 ≤ v i g)
    {q : G} (s : Sold v D (fun i => max (F i) (v i q)) A)
    (low : Sold v D F (Function.update A k T)) (kd : k ∈ D)
    (qt : q ∈ T) :
    Sold v D (fun i => max (F i) (v i q)) (Function.update A k T) := by
  refine s.exchange low kd ?_
  intro i _ gt
  have hq : F i < v i q := by simpa using gt
  rw [max_eq_right hq.le,← v_one v i q]
  exact v_mono v nn i (singleton_subset_iff.mpr qt)

theorem Sold.insert_packet [DecidableEq G] (nn : ∀ i g, 0 ≤ v i g)
    (s : Sold v D F A)
    (low : Sold v D H (Function.update A k T)) (kd : k ∈ D)
    (head : ∀ i ∈ D, H i < F i → ∃ R ⊆ T, F i ≤ value v i R) :
    Sold v D F (Function.update A k T) := by
  refine s.exchange low kd ?_
  intro i hi gt
  obtain ⟨R,sub,le⟩ := head i hi gt
  exact le.trans (v_mono v nn i sub)

/-- Restrict a permutation to an invariant finite set. -/
theorem part (σ : Equiv.Perm I) (D : Finset I) (maps : ∀ i ∈ D, σ i ∈ D) :
    ∃ τ : Equiv.Perm I, Within D τ ∧ ∀ i ∈ D, τ i = σ i := by
  let f : I → I := fun i => if i ∈ D then σ i else i
  have inj : Function.Injective f := by
    intro i j h
    by_cases hi : i ∈ D <;> by_cases hj : j ∈ D
    · exact σ.injective (by simpa [f,hi,hj] using h)
    · have e : σ i = j := by simpa [f,hi,hj] using h
      exact (hj (e ▸ maps i hi)).elim
    · have e : i = σ j := by simpa [f,hi,hj] using h
      exact (hi (e.symm ▸ maps j hj)).elim
    · simpa [f,hi,hj] using h
  refine ⟨Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩,?_,?_⟩
  · intro i hi; change f i = i; simp [f,hi]
  · intro i hi; change f i = σ i; simp [f,hi]

theorem closed_iff (σ : Equiv.Perm I) (D : Finset I) (maps : ∀ i ∈ D, σ i ∈ D) (i : I) :
    σ i ∈ D ↔ i ∈ D := by
  have im : D.image σ = D :=
    eq_of_subset_of_card_le (image_subset_iff.mpr maps)
      (by rw [card_image_of_injective _ σ.injective])
  constructor
  · intro hi
    rw [← im] at hi
    obtain ⟨j,hj,e⟩ := mem_image.mp hi
    exact σ.injective e ▸ hj
  · exact maps _

theorem restrict (σ : Equiv.Perm I) (maps : ∀ i ∈ D, σ i ∈ D)
    (pay : ∀ i ∈ D, F i ≤ value v i (A (σ i))) : Sold v D F A := by
  obtain ⟨τ,hτ,eq⟩ := part σ D maps
  exact ⟨τ,hτ,fun i hi => by rw [eq _ hi]; exact pay i hi⟩

theorem Sold.split (hσ : Within D σ) (pay : ∀ i ∈ D, F i ≤ value v i (A (σ i)))
    (sub : L ⊆ D) (maps : ∀ i ∈ L, σ i ∈ L) :
    Sold v L F A ∧ Sold v (D \ L) F A := by
  refine ⟨restrict σ maps (fun i hi => pay i (sub hi)),restrict σ ?_ ?_⟩
  · intro i hi
    obtain ⟨id,il⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hσ.mem id,fun he => il ((closed_iff σ L maps i).mp he)⟩
  · exact fun i hi => pay _ (mem_sdiff.mp hi).1

theorem Sold.join (s : Sold v D F A) (t : Sold v L F A) (dis : Disjoint D L) :
    Sold v (D ∪ L) F A := by
  obtain ⟨σ,hσ,pay⟩ := s
  obtain ⟨τ,hτ,qay⟩ := t
  refine ⟨σ.trans τ,?_,?_⟩
  · intro i hi
    simp only [mem_union,not_or] at hi
    simp [hσ _ hi.1,hτ _ hi.2]
  · intro i hi
    rcases mem_union.mp hi with id|il
    · rw [Equiv.trans_apply,hτ _ (disjoint_left.mp dis (hσ.mem id))]
      exact pay _ id
    · rw [Equiv.trans_apply,hσ _ (disjoint_left.mp dis.symm il)]
      exact qay _ il

end
#print axioms Sold.raise
#print axioms Sold.absorb
#print axioms Sold.insert_packet
#print axioms Sold.split
#print axioms Sold.join
end EFXNPlusFive.Exchange
