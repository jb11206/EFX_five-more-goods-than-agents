import EFXNPlusFive.BasicCases
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
# Initial finite frontier: the selector and its physical accounting

Partial maps are disjoint nonempty labelled bundles, not equivalence classes.
A zero-priced free good still makes a row's utility/cardinality score rise
when it is safely appended. No genericity or positivity is used here.
-/
namespace EFXNPlusFive.Early
open Finset

variable {I G A : Type*}

/-- Lexicographic priority in the form used by a local remount:
a strict gain is impossible unless an earlier row strictly loses. -/
def PriorityMax {R : Type*} [LinearOrder R] (rank : I → ℕ)
    (score : A → I → R) (D : A → Prop) (a : A) : Prop :=
  ∀ b, D b → ∀ i, score a i < score b i →
    ∃ j, rank j < rank i ∧ score b j < score a j

/-- Finite selector with an arbitrary injective priority. The domain can
encode floors, shapes, or any other constraints on actual placements. -/
theorem exists_priorityMax {R : Type*} [LinearOrder R] [Fintype I] [Fintype A]
    (rank : I → ℕ) (hrank : Function.Injective rank)
    (score : A → I → R) (D : A → Prop) (hne : ∃ a, D a) :
    ∃ a, D a ∧ PriorityMax rank score D a := by
  classical
  have step (k : ℕ) : ∃ a, D a ∧ ∀ b, D b → ∀ i, rank i < k →
      score a i < score b i → ∃ j, rank j < rank i ∧ score b j < score a j := by
    induction k with
    | zero =>
      obtain ⟨a, ha⟩ := hne
      exact ⟨a,ha,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨a, ha, hopt⟩ := ih
      by_cases hm : ∃ i, rank i = k
      · obtain ⟨i, hi⟩ := hm
        let C := univ.filter (fun b => D b ∧ ∀ j, rank j < k → score b j = score a j)
        have haC : a ∈ C := mem_filter.mpr ⟨mem_univ _,ha,fun _ _ => rfl⟩
        obtain ⟨x, hx, hmax⟩ := exists_max_image C (fun b => score b i) ⟨a,haC⟩
        obtain ⟨hD, heq⟩ := (mem_filter.mp hx).2
        refine ⟨x,hD,?_⟩
        intro b hb l hl hgain
        by_cases hlt : rank l < k
        · rw [heq l hlt] at hgain
          obtain ⟨j,hj,hlose⟩ := hopt b hb l hlt hgain
          exact ⟨j,hj,by rw [heq j (hj.trans hlt)]; exact hlose⟩
        have hli : l = i := hrank (by omega)
        subst l
        by_contra hbad
        have hn (j) (hj : rank j < k) : score a j ≤ score b j := by
          apply le_of_not_gt
          intro h
          exact hbad ⟨j,by omega,by rw [heq j hj]; exact h⟩
        have hbC : b ∈ C := by
          refine mem_filter.mpr ⟨mem_univ _,hb,?_⟩
          intro j hj
          apply le_antisymm _ (hn j hj)
          apply le_of_not_gt
          intro h
          obtain ⟨z,hz,hz'⟩ := hopt b hb j hj h
          exact (not_lt_of_ge (hn z (hz.trans hj))) hz'
        exact (not_lt_of_ge (hmax b hbC)) hgain
      · refine ⟨a,ha,?_⟩
        intro b hb i hi
        have hne' : rank i ≠ k := fun h => hm ⟨i,h⟩
        exact hopt b hb i (by omega)
  obtain ⟨a,ha,hop⟩ := step ((∑ i, rank i) + 1)
  refine ⟨a,ha,fun b hb i => hop b hb i ?_⟩
  have h : rank i ≤ ∑ j, rank j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

/-- Physical row improvement, with the packet size breaking utility ties. -/
def Better (v : I → G → ℝ) (i : I) (S T : Finset G) : Prop :=
  value v i S < value v i T ∨
    (value v i S = value v i T ∧ S.card < T.card)

theorem Better.trans {v : I → G → ℝ} {i : I} {S T U : Finset G}
    (h : Better v i S T) (k : Better v i T U) : Better v i S U := by
  rcases h with h | ⟨h,h'⟩ <;> rcases k with k | ⟨k,k'⟩
  · exact Or.inl (h.trans k)
  · exact Or.inl (h.trans_eq k)
  · exact Or.inl (h.symm ▸ k)
  · exact Or.inr ⟨h.trans k,h'.trans k'⟩

theorem Better.irrefl (v : I → G → ℝ) (i : I) (S : Finset G) :
    ¬ Better v i S S := by
  simp [Better]

/-- Ordinal code for (utility,cardinality); only strict order is required. -/
noncomputable def rowScore [Fintype G] (v : I → G → ℝ) (i : I)
    (S : Finset G) : ℕ := by
  classical
  exact (univ.filter (fun T => Better v i T S)).card

theorem Better.score_lt [Fintype G] {v : I → G → ℝ} {i : I} {S T : Finset G}
    (h : Better v i S T) : rowScore v i S < rowScore v i T := by
  classical
  apply card_lt_card
  refine ssubset_def.mpr ⟨?_,?_⟩
  · intro U hU
    obtain ⟨hm,hlt⟩ := mem_filter.mp hU
    exact mem_filter.mpr ⟨hm,Better.trans hlt h⟩
  · intro hsub
    exact Better.irrefl v i S (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ S,h⟩))).2

/-- Priority placing precisely the designated unprotected row last. -/
theorem priority_last [Fintype I] (d : I) :
    ∃ r : I → ℕ, Function.Injective r ∧ ∀ i, r i ≤ r d := by
  classical
  let e := Fintype.equivFin I
  let r (i : I) := if i = d then Fintype.card I else (e i).val
  refine ⟨r,?_,?_⟩
  · intro i j h
    by_cases hi : i = d <;> by_cases hj : j = d
    · exact hi.trans hj.symm
    · simp only [r,ite_eq_left hi,ite_eq_right hj] at h
      exact ((e j).isLt.ne h.symm).elim
    · simp only [r,ite_eq_right hi,ite_eq_left hj] at h
      exact ((e i).isLt.ne h).elim
    · simp only [r,ite_eq_right hi,ite_eq_right hj] at h
      exact e.injective (Fin.ext h)
  · intro i
    simp only [r, ite_eq_left rfl]
    split
    · exact le_rfl
    · exact (e i).isLt.le

variable [DecidableEq G] {v : I → G → ℝ} {B : I → Finset G}

/-- Partial allocation with disjoint nonempty seats and literal EFX. -/
structure Admissible (v : I → G → ℝ) (B : I → Finset G) : Prop where
  seated : ∀ i, (B i).Nonempty
  unique : ∀ i j g, g ∈ B i → g ∈ B j → i = j
  efx : LiteralEFX v B

theorem singleton_seed [Fintype I] [Fintype G] (v : I → G → ℝ)
    (hv : ∀ i g, 0 ≤ v i g) (hcard : Fintype.card I ≤ Fintype.card G) :
    ∃ B, Admissible v B := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun i => {f i},fun i => singleton_nonempty _,?_,?_⟩
  · intro i j g hi hj
    exact f.injective ((mem_singleton.mp hi).symm.trans (mem_singleton.mp hj))
  · intro i j g hg
    have hg' := mem_singleton.mp hg
    subst g
    simpa [value] using hv i (f i)

def SameOrBetter (v : I → G → ℝ) (i : I) (S T : Finset G) : Prop :=
  S = T ∨ Better v i S T

/-- Consequences of the selector needed for exchange proofs. -/
structure Selected (v : I → G → ℝ) (d : I) (B : I → Finset G)
    : Prop extends Admissible v B where
  noProtected : ∀ C, Admissible v C →
    (∀ i, i ≠ d → SameOrBetter v i (B i) (C i)) →
    (∃ i, i ≠ d ∧ Better v i (B i) (C i)) → False
  noGain : ∀ C, Admissible v C →
    (∀ i, SameOrBetter v i (B i) (C i)) →
    (∃ i, Better v i (B i) (C i)) → False

theorem exists_selected [Fintype I] [Fintype G] (v : I → G → ℝ) (d : I)
    (hv : ∀ i g, 0 ≤ v i g) (hcard : Fintype.card I ≤ Fintype.card G) :
    ∃ B, Selected v d B := by
  classical
  obtain ⟨r,hr,hlast⟩ := priority_last d
  obtain ⟨B,hB,hmax⟩ := exists_priorityMax r hr (fun C i => rowScore v i (C i))
    (Admissible v) (singleton_seed v hv hcard)
  have mono (i : I) (T : Finset G) (h : SameOrBetter v i (B i) T) :
      rowScore v i (B i) ≤ rowScore v i T := by
    rcases h with rfl | h
    · exact le_rfl
    · exact h.score_lt.le
  refine ⟨B,hB,?_,?_⟩
  · rintro C hC hweak ⟨i,_,hstrict⟩
    obtain ⟨j,hj,hlose⟩ := hmax C hC i hstrict.score_lt
    have hne : j ≠ d := by
      rintro rfl
      exact (not_lt_of_ge (hlast i)) hj
    exact (not_lt_of_ge (mono j (C j) (hweak j hne))) hlose
  · rintro C hC hweak ⟨i,hstrict⟩
    obtain ⟨j,_,hlose⟩ := hmax C hC i hstrict.score_lt
    exact (not_lt_of_ge (mono j (C j) (hweak j))) hlose

/-- The strongest packet property used in the free-pool replacement:
every deletion from the demanded ticket is affordable at the old bank. -/
def Guarded (v : I → G → ℝ) (B : I → Finset G) (T : Finset G) : Prop :=
  ∀ i g, g ∈ T → value v i (T.erase g) ≤ value v i (B i)

def Wanted (v : I → G → ℝ) (B : I → Finset G) (T : Finset G) : Prop :=
  ∃ i, value v i (B i) < value v i T

theorem minimal_ticket (hv : ∀ i g, 0 ≤ v i g)
    (P : Finset G) (hw : Wanted v B P) :
    ∃ T ⊆ P, T.Nonempty ∧ Wanted v B T ∧ Guarded v B T := by
  classical
  let D := P.powerset.filter (Wanted v B)
  have hP : P ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hw⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image D Finset.card ⟨P,hP⟩
  obtain ⟨hsub,hwT⟩ := mem_filter.mp hT
  have hTP := mem_powerset.mp hsub
  refine ⟨T,hTP,?_,hwT,?_⟩
  · apply nonempty_iff_ne_empty.mpr
    intro he
    obtain ⟨i,hgt⟩ := hwT
    have hnon := value_nonnegative v hv i (B i)
    exact (not_lt_of_ge hnon) (by simpa [he,value] using hgt)
  · intro i g hg
    apply le_of_not_gt
    intro h
    have he : T.erase g ∈ D := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset g T).trans hTP),i,h⟩
    exact (not_lt_of_ge (hmin _ he)) (card_lt_card (erase_ssubset hg))

variable {d : I}

/-- A guarded, nonempty improvement which overlaps no other packet gives
a genuine new physical allocation. -/
theorem Selected.no_single_change (h : Selected v d B) (i : I) (T : Finset G)
    (hne : T.Nonempty) (hdis : ∀ j, j ≠ i → Disjoint T (B j))
    (hguard : Guarded v B T) (hbetter : Better v i (B i) T) : False := by
  classical
  let C (j : I) := if j = i then T else B j
  have hon : C i = T := ite_eq_left rfl
  have hoff (j : I) (hj : j ≠ i) : C j = B j := ite_eq_right hj
  have hw (j) : value v j (B j) ≤ value v j (C j) := by
    by_cases hj : j = i
    · subst j
      rw [hon]
      exact hbetter.elim (fun a => a.le) (fun a => a.1.le)
    · rw [hoff j hj]
  refine h.noGain C ⟨?_,?_,?_⟩ ?_ ⟨i,by rw [hon]; exact hbetter⟩
  · intro j
    by_cases hj : j = i
    · simpa only [hj,hon] using hne
    · rw [hoff j hj]
      exact h.seated j
  · intro j k g hj hk
    by_cases hji : j = i <;> by_cases hki : k = i
    · exact hji.trans hki.symm
    · rw [hji,hon] at hj
      rw [hoff k hki] at hk
      exact (disjoint_left.mp (hdis k hki) hj hk).elim
    · rw [hki,hon] at hk
      rw [hoff j hji] at hj
      exact (disjoint_left.mp (hdis j hji) hk hj).elim
    · rw [hoff k hki] at hk
      rw [hoff j hji] at hj
      exact h.unique _ _ _ hj hk
  · intro j k g hg
    apply le_trans _ (hw j)
    by_cases hki : k = i
    · rw [hki,hon] at hg ⊢
      exact hguard j g hg
    · rw [hoff k hki] at hg ⊢
      exact h.efx j k g hg
  · intro j
    by_cases hj : j = i
    · subst j
      rw [hon]
      exact Or.inr hbetter
    · exact Or.inl (hoff j hj).symm

variable [Fintype I] [Fintype G]

/-- Unassigned physical labels. -/
def free (B : I → Finset G) : Finset G := univ \ univ.biUnion B

@[simp] theorem mem_free {g : G} : g ∈ free B ↔ ∀ j, g ∉ B j := by
  simp [free]

theorem complete_of_free_empty (h : Admissible v B) (he : free B = ∅) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  refine exists_efx_of_bundles v B ?_ h.unique h.efx
  intro g
  by_contra hn
  have hg : g ∈ free B := mem_free.mpr (fun j hj => hn ⟨j,hj⟩)
  simp [he] at hg

theorem Selected.free_paid (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    (i : I) : value v i (free B) ≤ value v i (B i) := by
  apply le_of_not_gt
  intro hgt
  obtain ⟨T,hsub,hne,⟨j,hbetter⟩,hguard⟩ := minimal_ticket hv (free B) ⟨i,hgt⟩
  apply h.no_single_change j T hne _ hguard (Or.inl hbetter)
  exact fun k _ => disjoint_left.mpr (fun _ hg => mem_free.mp (hsub hg) k)

/-- Rows owning more than a singleton. -/
def active (B : I → Finset G) : Finset I := univ.filter (fun j => 1 < (B j).card)

omit [DecidableEq G] [Fintype G] in
@[simp] theorem mem_active {j : I} : j ∈ active B ↔ 1 < (B j).card := by
  simp [active]

/-- The active labels plus every currently unassigned label. -/
def core (B : I → Finset G) : Finset G := free B ∪ (active B).biUnion B

omit [Fintype G] in
theorem Admissible.bare_of_not_active (h : Admissible v B) {j : I}
    (hj : j ∉ active B) : (B j).card = 1 := by
  rw [mem_active] at hj
  have := card_pos.mpr (h.seated j)
  omega

omit [Fintype G] in
theorem Admissible.multi_atom_paid (h : Admissible v B) (hv : ∀ i g, 0 ≤ v i g)
    (i j : I) (hj : j ∈ active B) (g : G) (hg : g ∈ B j) :
    v i g ≤ value v i (B i) := by
  obtain ⟨u,hu,hug⟩ := exists_mem_ne (mem_active.mp hj) g
  have hs : ({g} : Finset G) ⊆ (B j).erase u :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨hug.symm,hg⟩)
  simpa only [value,sum_singleton] using
    (value_mono_of_nonnegative v hv i hs).trans (h.efx i j u hu)

/-- [405]: this uses the original bank, not a hypothesised new matching. -/
theorem Selected.core_paid (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    (i : I) (g : G) (hg : g ∈ core B) : v i g ≤ value v i (B i) := by
  rcases mem_union.mp hg with hg | hg
  · have hs : ({g} : Finset G) ⊆ free B := singleton_subset_iff.mpr hg
    simpa only [value,sum_singleton] using
      (value_mono_of_nonnegative v hv i hs).trans (h.free_paid hv i)
  · obtain ⟨j,hj,hgj⟩ := mem_biUnion.mp hg
    exact h.toAdmissible.multi_atom_paid hv i j hj g hgj

omit [Fintype I] [Fintype G] in
theorem Admissible.card_packets (h : Admissible v B) (S : Finset I) :
    (S.biUnion B).card = ∑ j ∈ S, (B j).card := by
  apply card_biUnion
  intro i _ j _ hij
  exact disjoint_left.mpr (fun g hi hj => hij (h.unique i j g hi hj))

theorem Admissible.full_count (h : Admissible v B) :
    (free B).card + (∑ i, (B i).card) = Fintype.card G := by
  have e := card_sdiff_add_card_eq_card (subset_univ (univ.biUnion B))
  rw [h.card_packets,card_univ] at e
  exact e

theorem Admissible.excess_count (h : Admissible v B)
    (hcard : Fintype.card G = Fintype.card I + 5) :
    (free B).card + (active B).card +
      (∑ i ∈ active B, ((B i).card - 2)) = 5 := by
  have h₁ : (∑ i, ((B i).card - 1)) + Fintype.card I = ∑ i, (B i).card := by
    rw [← card_univ,card_eq_sum_ones,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have := card_pos.mpr (h.seated i)
    omega
  have h₂ : (active B).card + (∑ i ∈ active B, ((B i).card - 2)) =
      ∑ i, ((B i).card - 1) := by
    rw [card_eq_sum_ones (active B),← sum_add_distrib]
    calc
      _ = ∑ i ∈ active B, ((B i).card - 1) := by
        apply sum_congr rfl
        intro i hi
        have := mem_active.mp hi
        omega
      _ = _ := by
        apply sum_subset (subset_univ _)
        intro i _ hi
        rw [h.bare_of_not_active hi,Nat.sub_self]
  have := h.full_count
  omega

theorem Admissible.core_card (h : Admissible v B)
    (hcard : Fintype.card G = Fintype.card I + 5) :
    (core B).card = (active B).card + 5 := by
  have hd : Disjoint (free B) ((active B).biUnion B) := by
    apply disjoint_left.mpr
    intro g hg hact
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hact
    exact mem_free.mp hg i hi
  have he : (∑ i ∈ active B, (B i).card) =
      (∑ i ∈ active B, ((B i).card - 2)) + (active B).card * 2 := by
    rw [← sum_const_nat (f := fun _ : I => 2) (fun _ _ => rfl),← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_active.mp hi
    omega
  rw [core,card_union_of_disjoint hd,h.card_packets,he]
  have := h.excess_count hcard
  omega

/-- The two labelled packet patterns at the final arithmetic step. -/
def Shape322 (B : I → Finset G) : Prop :=
  (active B).card = 3 ∧ ∃ t ∈ active B, (B t).card = 3 ∧
    ∀ j ∈ active B, j ≠ t → (B j).card = 2

def Shape2222 (B : I → Finset G) : Prop :=
  (active B).card = 4 ∧ ∀ j ∈ active B, (B j).card = 2

theorem Admissible.tight_pairs (h : Admissible v B)
    (hcard : Fintype.card G = Fintype.card I + 5)
    (htight : (free B).card + (active B).card = 5) :
    ∀ i ∈ active B, (B i).card = 2 := by
  have hs := h.excess_count hcard
  intro i hi
  have hle : (B i).card - 2 ≤ ∑ j ∈ active B, ((B j).card - 2) :=
    single_le_sum (f := fun k => (B k).card - 2) (fun _ _ => Nat.zero_le _) hi
  have := mem_active.mp hi
  omega

theorem Admissible.one_free_shapes (h : Admissible v B)
    (hcard : Fintype.card G = Fintype.card I + 5)
    (hf : (free B).card = 1) (hm : 3 ≤ (active B).card) :
    Shape322 B ∨ Shape2222 B := by
  classical
  have hs := h.excess_count hcard
  by_cases h4 : (active B).card = 4
  · exact Or.inr ⟨h4,h.tight_pairs hcard (by omega)⟩
  have h3 : (active B).card = 3 := by omega
  have hone : (∑ j ∈ active B, ((B j).card - 2)) = 1 := by omega
  obtain ⟨i,hi,hpos⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne hone Nat.one_ne_zero)
  have hr := sum_erase_add (active B) (fun j => (B j).card - 2) hi
  refine Or.inl ⟨h3,i,hi,by omega,?_⟩
  intro j hj hji
  have hle : (B j).card - 2 ≤ ∑ k ∈ (active B).erase i, ((B k).card - 2) :=
    single_le_sum (f := fun k => (B k).card - 2) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hji,hj⟩)
  have := mem_active.mp hj
  omega

omit [DecidableEq G] [Fintype I] [Fintype G] in
/-- A closed finite demand graph admits a nonempty cyclic support.  The
inverse selector g transfers ticket g i to its actual buyer i. No simplicity
hypothesis on the original demand graph is imposed. -/
theorem finite_rotation (O : Finset I) (hne : O.Nonempty)
    (f : I → I) (hf : ∀ j ∈ O, f j ∈ O) :
    ∃ S ⊆ O, S.Nonempty ∧ ∃ g : I → I, ∀ i ∈ S, g i ∈ S ∧ f (g i) = i := by
  classical
  let D := O.powerset.filter (fun S => S.Nonempty ∧ ∀ j ∈ S, f j ∈ S)
  have ho : O ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hne,hf⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image D Finset.card ⟨O,ho⟩
  obtain ⟨hsub,hneS,hstay⟩ := mem_filter.mp hs
  have hso := mem_powerset.mp hsub
  have hfs : S.image f ⊆ S := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hstay j hj
  have himg : S.image f ∈ D := mem_filter.mpr
    ⟨mem_powerset.mpr (hfs.trans hso),hneS.image f,fun i hi => mem_image_of_mem f (hfs hi)⟩
  have he : S.image f = S := eq_of_subset_of_card_le hfs (hmin _ himg)
  have hpre (i) (hi : i ∈ S) : ∃ j ∈ S, f j = i :=
    mem_image.mp (show i ∈ S.image f by rw [he]; exact hi)
  refine ⟨S,hso,hneS,fun i => if hi : i ∈ S then Classical.choose (hpre i hi) else i,?_⟩
  intro i hi
  simp only [dite_eq_left hi]
  exact Classical.choose_spec (hpre i hi)

omit [Fintype I] [Fintype G] in
/-- Simultaneously realise disjoint tickets on a closed support. A ticket
may use the buyer's own bundle, since that buyer also participates. Distinct
tickets with the same designated buyer need not be disjoint: at most one is
chosen in the rotation. -/
theorem Admissible.physical_rotation (h : Admissible v B)
    (O : Finset I) (hne : O.Nonempty) (f : I → I) (T : I → Finset G)
    (hf : ∀ j ∈ O, f j ∈ O)
    (ht : ∀ j ∈ O, (T j).Nonempty)
    (hsep : ∀ j ∈ O, ∀ k, j ≠ k → f j ≠ k → Disjoint (T j) (B k))
    (hdist : ∀ j ∈ O, ∀ k ∈ O, f j ≠ f k → Disjoint (T j) (T k)) :
    ∃ S ⊆ O, S.Nonempty ∧ ∃ C : I → Finset G,
      (∀ i, (C i).Nonempty) ∧ (∀ i j g, g ∈ C i → g ∈ C j → i = j) ∧
      (∀ i ∉ S, C i = B i) ∧
      (∀ i ∈ S, ∃ j ∈ S, f j = i ∧ C i = T j) := by
  classical
  obtain ⟨S,hso,hs,g,hg⟩ := finite_rotation O hne f hf
  let C (i : I) := if i ∈ S then T (g i) else B i
  have hon (i) (hi : i ∈ S) : C i = T (g i) := ite_eq_left hi
  have hoff (i) (hi : i ∉ S) : C i = B i := ite_eq_right hi
  have hcross (i j) (hi : i ∈ S) (hj : j ∉ S) : Disjoint (C i) (C j) := by
    rw [hon i hi,hoff j hj]
    obtain ⟨hgi,hfi⟩ := hg i hi
    apply hsep (g i) (hso hgi) j
    · exact fun e => hj (e ▸ hgi)
    · rw [hfi]
      exact fun e => hj (e ▸ hi)
  refine ⟨S,hso,hs,C,?_,?_,hoff,fun i hi => ⟨g i,(hg i hi).1,(hg i hi).2,hon i hi⟩⟩
  · intro i
    by_cases hi : i ∈ S
    · rw [hon i hi]
      exact ht (g i) (hso (hg i hi).1)
    · rw [hoff i hi]
      exact h.seated i
  · intro i j a ha hb
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · by_contra hij
      rw [hon i hi] at ha
      rw [hon j hj] at hb
      have hne' : f (g i) ≠ f (g j) := by rw [(hg i hi).2,(hg j hj).2]; exact hij
      exact disjoint_left.mp (hdist _ (hso (hg i hi).1) _ (hso (hg j hj).1) hne') ha hb
    · exact (disjoint_left.mp (hcross i j hi hj) ha hb).elim
    · exact (disjoint_left.mp (hcross j i hj hi) hb ha).elim
    · rw [hoff i hi] at ha
      rw [hoff j hj] at hb
      exact h.unique i j a ha hb

omit [Fintype I] [Fintype G] in
theorem Selected.no_strict_rotation (h : Selected v d B)
    (O : Finset I) (hne : O.Nonempty) (f : I → I) (T : I → Finset G)
    (hf : ∀ j ∈ O, f j ∈ O)
    (ht : ∀ j ∈ O, (T j).Nonempty)
    (hsep : ∀ j ∈ O, ∀ k, j ≠ k → f j ≠ k → Disjoint (T j) (B k))
    (hdist : ∀ j ∈ O, ∀ k ∈ O, f j ≠ f k → Disjoint (T j) (T k))
    (hw : ∀ j ∈ O, value v (f j) (B (f j)) < value v (f j) (T j))
    (hguard : ∀ j ∈ O, Guarded v B (T j)) : False := by
  obtain ⟨S,hso,hs,C,hneC,huniq,hoff,hon⟩ :=
    h.toAdmissible.physical_rotation O hne f T hf ht hsep hdist
  have gain (i) (hi : i ∈ S) : value v i (B i) < value v i (C i) := by
    obtain ⟨j,hj,rfl,he⟩ := hon i hi
    rw [he]
    exact hw j (hso hj)
  have hweak (i) : value v i (B i) ≤ value v i (C i) := by
    by_cases hi : i ∈ S
    · exact (gain i hi).le
    · rw [hoff i hi]
  obtain ⟨i,hi⟩ := hs
  refine h.noGain C ⟨hneC,huniq,?_⟩ ?_ ⟨i,Or.inl (gain i hi)⟩
  · intro k j a ha
    apply le_trans _ (hweak k)
    by_cases hj : j ∈ S
    · obtain ⟨l,hl,_,he⟩ := hon j hj
      rw [he] at ha ⊢
      exact hguard l (hso hl) k a ha
    · rw [hoff j hj] at ha ⊢
      exact h.efx k j a ha
  · intro j
    by_cases hj : j ∈ S
    · exact Or.inr (Or.inl (gain j hj))
    · exact Or.inl (hoff j hj).symm

/-- Sources have no strict whole-bundle envier, including at tied prices. -/
def Source (v : I → G → ℝ) (B : I → Finset G) (j : I) : Prop :=
  ¬ Wanted v B (B j)

noncomputable def sources (v : I → G → ℝ) (B : I → Finset G) : Finset I := by
  classical
  exact univ.filter (Source v B)

omit [DecidableEq G] [Fintype G] in
@[simp] theorem mem_sources {j : I} : j ∈ sources v B ↔ Source v B j := by
  classical
  simp [sources]

omit [DecidableEq G] [Fintype I] [Fintype G] in
theorem Source.paid {j : I} (hj : Source v B j) (i : I) :
    value v i (B j) ≤ value v i (B i) :=
  le_of_not_gt (fun h => hj ⟨i,h⟩)

/-- The demanded part after a failed offer. -/
structure Ticket (v : I → G → ℝ) (B : I → Finset G)
    (j : I) (g : G) (T : Finset G) : Prop where
  sub : T ⊆ insert g (B j)
  small : T.card ≤ (B j).card
  ne : T.Nonempty
  want : Wanted v B T
  guard : Guarded v B T

theorem Selected.offer (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    (j : I) {g : G} (hg : g ∈ free B) : ∃ T, Ticket v B j g T := by
  have hgj := mem_free.mp hg j
  have hcard := card_insert_of_notMem hgj
  have hweak := value_mono_of_nonnegative v hv j (subset_insert g (B j))
  have hgain : Better v j (B j) (insert g (B j)) := by
    rcases lt_or_eq_of_le hweak with hl | he
    · exact Or.inl hl
    · exact Or.inr ⟨he,by omega⟩
  have hsep (k) (hk : k ≠ j) : Disjoint (insert g (B j)) (B k) := by
    apply disjoint_left.mpr
    intro a ha hb
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_free.mp hg k hb
    · exact hk (h.unique k j a hb ha)
  have hbad : ¬ Guarded v B (insert g (B j)) :=
    fun hguard => h.no_single_change j _ (insert_nonempty _ _) hsep hguard hgain
  unfold Guarded at hbad
  push Not at hbad
  obtain ⟨i,u,hu,hgt⟩ := hbad
  obtain ⟨T,hsub,hne,hw,hguard⟩ :=
    minimal_ticket hv ((insert g (B j)).erase u) ⟨i,hgt⟩
  have hc := card_erase_add_one hu
  have hle := card_le_card hsub
  exact ⟨T,hsub.trans (erase_subset _ _),by omega,hne,hw,hguard⟩

omit [Fintype I] [Fintype G] in
theorem Ticket.contains_offer {j : I} {g : G} {T : Finset G}
    (ht : Ticket v B j g T) (hs : Source v B j) (hv : ∀ i g, 0 ≤ v i g) :
    g ∈ T := by
  by_contra hg
  have hsub : T ⊆ B j := by
    intro a ha
    rcases mem_insert.mp (ht.sub ha) with rfl | h
    · exact (hg ha).elim
    · exact h
  obtain ⟨i,hi⟩ := ht.want
  exact (not_lt_of_ge ((value_mono_of_nonnegative v hv i hsub).trans (hs.paid i))) hi

theorem Ticket.two_le {j : I} {g : G} {T : Finset G}
    (ht : Ticket v B j g T) (h : Selected v d B) (hs : Source v B j)
    (hv : ∀ i g, 0 ≤ v i g) (hg : g ∈ free B) : 2 ≤ T.card := by
  have hmem := ht.contains_offer hs hv
  by_contra! hlt
  have he : ({g} : Finset G) = T :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by rw [card_singleton]; omega)
  have hsub : T ⊆ free B := by rw [← he]; exact singleton_subset_iff.mpr hg
  obtain ⟨i,hi⟩ := ht.want
  exact (not_lt_of_ge ((value_mono_of_nonnegative v hv i hsub).trans (h.free_paid hv i))) hi

theorem Selected.sources_active (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    (hne : (free B).Nonempty) : sources v B ⊆ active B := by
  obtain ⟨g,hg⟩ := hne
  intro j hj
  obtain ⟨T,hT⟩ := h.offer hv j hg
  exact mem_active.mpr ((hT.two_le h (mem_sources.mp hj) hv hg).trans hT.small)

/-- Non-sources point to buyers of their old packets. Sources point to
buyers of their failed offers. Distinct free offers make the whole family
disjoint before taking a single closed rotation. -/
theorem Selected.free_lt_sources (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g) :
    (free B).card < (sources v B).card := by
  classical
  by_contra! hle
  have hle' : Fintype.card ↥(sources v B) ≤ Fintype.card ↥(free B) := by
    simpa only [Fintype.card_coe] using hle
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle'
  let U (j : I) := if hj : j ∈ sources v B then
      ({(e ⟨j,hj⟩).val} : Finset G) else ∅
  have hfree (j) : U j ⊆ free B := by
    by_cases hj : j ∈ sources v B
    · simp only [U,dite_eq_left hj]
      exact singleton_subset_iff.mpr (e ⟨j,hj⟩).property
    · simp only [U,dite_eq_right hj]
      exact empty_subset _
  have hu (j k) {a : G} (hj : a ∈ U j) (hk : a ∈ U k) : j = k := by
    by_cases hjs : j ∈ sources v B <;> by_cases hks : k ∈ sources v B
    · simp only [U,dite_eq_left hjs,dite_eq_left hks,mem_singleton] at hj hk
      have eq : e ⟨j,hjs⟩ = e ⟨k,hks⟩ := Subtype.ext (hj.symm.trans hk)
      exact congrArg Subtype.val (e.injective eq)
    · simp only [U,dite_eq_right hks,notMem_empty] at hk
    · simp only [U,dite_eq_right hjs,notMem_empty] at hj
    · simp only [U,dite_eq_right hjs,notMem_empty] at hj
  have ht (j : I) : ∃ T, T ⊆ U j ∪ B j ∧ T.Nonempty ∧
      Guarded v B T ∧ ∃ i, value v i (B i) < value v i T := by
    by_cases hj : j ∈ sources v B
    · obtain ⟨T,hT⟩ := h.offer hv j (e ⟨j,hj⟩).property
      refine ⟨T,?_,hT.ne,hT.guard,hT.want⟩
      simp only [U,dite_eq_left hj,singleton_union]
      exact hT.sub
    · have hw : Wanted v B (B j) := by
        by_contra hw
        exact hj (mem_sources.mpr hw)
      exact ⟨B j,subset_union_right,h.seated j,fun i => h.efx i j,hw⟩
  choose T hsub hne hguard hw using ht
  choose f hf using hw
  refine h.no_strict_rotation univ ⟨d,mem_univ _⟩ f T
    (fun _ _ => mem_univ _) (fun j _ => hne j) ?_ ?_
    (fun j _ => hf j) (fun j _ => hguard j)
  · intro j _ k hjk _
    apply disjoint_left.mpr
    intro a ha hb
    rcases mem_union.mp (hsub j ha) with hj | hj
    · exact mem_free.mp (hfree j hj) k hb
    · exact hjk (h.unique _ _ _ hj hb)
  · intro j _ k _ hne'
    apply disjoint_left.mpr
    intro a ha hb
    rcases mem_union.mp (hsub j ha) with hj | hj <;>
      rcases mem_union.mp (hsub k hb) with hk | hk
    · exact hne' (congrArg f (hu _ _ hj hk))
    · exact mem_free.mp (hfree j hj) k hk
    · exact mem_free.mp (hfree k hk) j hj
    · exact hne' (congrArg f (h.unique _ _ _ hj hk))

/-- Exhaustive sizes before the two orbit eliminations. The two leftovers
are precisely two active sources with a single free label, or three paired
sources with two free labels. -/
theorem Selected.preliminary (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    (hcard : Fintype.card G = Fintype.card I + 5) :
    (∃ a : OwnerMap I G, IsEFX v a) ∨
    ((free B).card = 1 ∧ (Shape322 B ∨ Shape2222 B)) ∨
    ((free B).card = 1 ∧ sources v B = active B ∧ (active B).card = 2) ∨
    ((free B).card = 2 ∧ sources v B = active B ∧ (active B).card = 3 ∧
      ∀ j ∈ active B, (B j).card = 2) := by
  by_cases he : free B = ∅
  · exact Or.inl (complete_of_free_empty h.toAdmissible he)
  have hne := nonempty_iff_ne_empty.mpr he
  have hp := card_pos.mpr hne
  have hs := h.free_lt_sources hv
  have hsub := h.sources_active hv hne
  have hc := card_le_card hsub
  have ht := h.toAdmissible.excess_count hcard
  right
  by_cases hf : (free B).card = 1
  · by_cases h3 : 3 ≤ (active B).card
    · exact Or.inl ⟨hf,h.toAdmissible.one_free_shapes hcard hf h3⟩
    · exact Or.inr (Or.inl ⟨hf,eq_of_subset_of_card_le hsub (by omega),by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega,eq_of_subset_of_card_le hsub (by omega),by omega,
      h.toAdmissible.tight_pairs hcard (by omega)⟩)

#print axioms exists_selected
#print axioms Selected.preliminary
#print axioms Selected.core_paid
#print axioms Admissible.core_card

end EFXNPlusFive.Early
