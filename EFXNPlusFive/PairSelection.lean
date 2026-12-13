import EFXNPlusFive.PaidInventory
import EFXNPlusFive.VacantMenu
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-!
# One-vacancy selection by a single joint maximum

Keep the original occupied floors and maximise the sum off the vacancy
over both kinds of missing packet: an active triple, or an outside single
plus an active atom. The missing packet must pay the active floor somewhere.
Any unaffordable head is an ordinary packet and its deleted label is active.
Exchanging this head for its claimant's receipt leaves an admissible missing
packet, witnessed at that claimant. No price of the vacant row is optimised.
-/

namespace EFXNPlusFive
open Finset

variable {I G : Type*} [DecidableEq G]

namespace PairSelection

/-- Every occupied packet is a pair from C or a singleton outside C. -/
def Regular (C U : Finset G) : Prop :=
  (U.card = 2 ∧ U ⊆ C) ∨ ∃ q, q ∉ C ∧ U = {q}

/-- An admissible missing packet consists of an ordinary packet and
one additional active atom. -/
def Extra (C T : Finset G) : Prop :=
  (T.card = 3 ∧ T ⊆ C) ∨ ∃ t q, t ∈ C ∧ q ∉ C ∧ T = {t,q}

variable {C U T : Finset G} {x : G}

theorem Regular.add (h : Regular C U) (hx : x ∈ C) (hn : x ∉ U) :
    Extra C (insert x U) := by
  rcases h with ⟨hc, hu⟩ | ⟨q, hq, rfl⟩
  · exact Or.inl ⟨by rw [card_insert_of_notMem hn, hc], insert_subset hx hu⟩
  · exact Or.inr ⟨x, q, hx, hq, rfl⟩

theorem Extra.shape (h : Extra C T) : (T.card = 3 ∧ T ⊆ C) ∨ T.card = 2 := by
  rcases h with h | ⟨t, q, ht, hq, rfl⟩
  · exact Or.inl h
  · exact Or.inr (card_pair (fun he => hq (he ▸ ht)))

/-- Deleting the outside singleton itself only exposes an active atom.
Every other deletion removes an active atom and frees an ordinary packet. -/
theorem Extra.head (h : Extra C T) (hx : x ∈ T) :
    (x ∈ C ∧ Regular C (T.erase x)) ∨ ∃ g ∈ C, T.erase x = {g} := by
  rcases h with ⟨hc, ht⟩ | ⟨t, q, ht, hq, rfl⟩
  · exact Or.inl ⟨ht hx, Or.inl ⟨by rw [card_erase_of_mem hx, hc],
      (erase_subset x T).trans ht⟩⟩
  · have hne : t ≠ q := fun he => hq (he ▸ ht)
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inl ⟨ht, Or.inr ⟨q, hq, erase_insert (by simpa using hne)⟩⟩
    · exact Or.inr ⟨t, ht, by rw [erase_insert_of_ne hne, erase_singleton]; rfl⟩

/-- A candidate menu does not assume affordability of the missing heads. -/
structure Candidate (v : I → G → ℝ) (C : Finset G) (W : I → Finset G)
    (s : I) (A : I → Finset G) : Prop where
  cover : ∀ g, ∃ i, g ∈ A i
  unique : ∀ i j g, g ∈ A i → g ∈ A j → i = j
  ordinary : ∀ i, i ≠ s → Regular C (A i)
  missing : Extra C (A s)
  floor : ∀ i, i ≠ s → value v i (W i) ≤ value v i (A i)
  witness : ∃ i, ∀ g ∈ C, v i g ≤ value v i (A s)
  supported : (A s).card = 3 → ∃ i Q, Q ⊆ A s ∧ Q.card = 2 ∧ ∀ g ∈ C, v i g ≤ value v i Q

variable {v : I → G → ℝ} {P : Finset I} {W A : I → Finset G} {s i : I}

theorem start [Fintype I] [Fintype G] (h : PaidFour v C P W)
    (hv : ∀ i g, 0 ≤ v i g) (hex : Fintype.card G = Fintype.card I + 5)
    (hs : s ∈ P) : ∃ A, Candidate v C W s A := by
  classical
  obtain ⟨T, hc, ht, hu, hsub, hpair, hprice⟩ := h.release hex hs
  let A (j : I) := if j = s then T else W j
  have has : A s = T := ite_eq_left rfl
  have hao (j : I) (hj : j ≠ s) : A j = W j := ite_eq_right hj
  refine ⟨A, ?_, ?_, ?_, Or.inl (by rw [has]; exact ⟨hc, ht⟩), ?_, ?_, ?_⟩
  · intro g
    by_cases hg : g ∈ T
    · exact ⟨s, by rwa [has]⟩
    by_contra hn
    apply hg
    exact (hu g).2 fun j hj hgj => hn ⟨j, by rwa [hao j hj]⟩
  · intro j k g hj hk
    by_cases hjs : j = s
    · subst j
      rw [has] at hj
      by_contra hne
      exact (hu g).1 hj k (Ne.symm hne) (by rwa [← hao k (Ne.symm hne)])
    rw [hao j hjs] at hj
    by_cases hks : k = s
    · subst k
      rw [has] at hk
      exact ((hu g).1 hk j hjs hj).elim
    exact h.unique j k g hj (by rwa [← hao k hks])
  · intro j hj
    rw [hao j hj]
    by_cases hp : j ∈ P
    · exact Or.inl (h.pair j hp)
    · exact Or.inr (h.bare j hp)
  · intro j hj
    rw [hao j hj]
  · refine ⟨s, ?_⟩
    intro g hg
    rw [has]
    exact (hprice g hg).trans (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hv s q))
  · exact fun _ => ⟨s, W s, by rwa [has], hpair, hprice⟩

/-- Exchange the packets of s and i except that x stays at s.
For each good other than x this is the same physical permutation. -/
theorem swap_except (hc : ∀ g, ∃ j, g ∈ A j)
    (hu : ∀ j k g, g ∈ A j → g ∈ A k → j = k)
    (hi : i ≠ s) (hx : x ∈ A s) :
    ∃ B : I → Finset G, (∀ g, ∃ j, g ∈ B j) ∧
      (∀ j k g, g ∈ B j → g ∈ B k → j = k) ∧
      B s = insert x (A i) ∧ B i = (A s).erase x ∧
      ∀ j, j ≠ s → j ≠ i → B j = A j := by
  classical
  let σ := Equiv.swap s i
  let B (j : I) := if j = s then insert x (A (σ j)) else (A (σ j)).erase x
  have hs : B s = insert x (A i) := by simp [B, σ]
  have hxi (j : I) (hj : x ∈ B j) : j = s := by
    by_contra hne
    exact (notMem_erase x (A (σ j))) (by simpa only [B, ite_eq_right hne] using hj)
  have hm (g : G) (hg : g ≠ x) (j : I) : g ∈ B j ↔ g ∈ A (σ j) := by
    by_cases hj : j = s <;> simp [B, hj, hg]
  refine ⟨B, ?_, ?_, hs, by simp [B, σ, hi], ?_⟩
  · intro g
    by_cases hg : g = x
    · subst g
      exact ⟨s, by rw [hs]; exact mem_insert_self _ _⟩
    obtain ⟨k, hk⟩ := hc g
    exact ⟨σ.symm k, (hm g hg _).2 (by simpa using hk)⟩
  · intro j k g hj hk
    by_cases hg : g = x
    · subst g
      exact (hxi j hj).trans (hxi k hk).symm
    exact σ.injective (hu _ _ g ((hm g hg _).1 hj) ((hm g hg _).1 hk))
  · intro j hjs hji
    have hn : x ∉ A j := fun hh => hjs (hu j s _ hh hx)
    simp only [B, σ, ite_eq_right hjs, Equiv.swap_apply_of_ne_of_ne hjs hji,
      erase_eq_of_notMem hn]

theorem improve (h : Candidate v C W s A)
    (hv : ∀ i g, 0 ≤ v i g)
    (hw : ∀ i g, g ∈ C → v i g ≤ value v i (W i))
    (hi : i ≠ s) (hx : x ∈ A s)
    (hgt : value v i (A i) < value v i ((A s).erase x)) :
    ∃ B, Candidate v C W s B ∧
      (∀ j, j ≠ s → value v j (A j) ≤ value v j (B j)) ∧
      value v i (A i) < value v i (B i) := by
  have hpaid (g : G) (hg : g ∈ C) : v i g ≤ value v i (A i) :=
    (hw i g hg).trans (h.floor i hi)
  obtain ⟨hxc, hreg⟩ : x ∈ C ∧ Regular C ((A s).erase x) := by
    rcases h.missing.head hx with hgood | ⟨g, hg, he⟩
    · exact hgood
    · exact (not_lt_of_ge (show value v i ((A s).erase x) ≤ value v i (A i) by
        simpa [he, value] using hpaid g hg) hgt).elim
  obtain ⟨B, hc, hu, hs, hbi, hrest⟩ := swap_except h.cover h.unique hi hx
  have hnew : value v i (A i) < value v i (B i) := by rwa [hbi]
  have hgain (j : I) (hj : j ≠ s) : value v j (A j) ≤ value v j (B j) := by
    by_cases hij : j = i
    · exact hij.symm ▸ hnew.le
    · rw [hrest j hj hij]
  refine ⟨B, ⟨hc, hu, ?_, ?_, fun j hj => (h.floor j hj).trans (hgain j hj), ?_, ?_⟩,
    hgain, hnew⟩
  · intro j hj
    by_cases hij : j = i
    · rwa [hij, hbi]
    · rw [hrest j hj hij]
      exact h.ordinary j hj
  · rw [hs]
    exact (h.ordinary i hi).add hxc (fun hh => hi (h.unique i s _ hh hx))
  · refine ⟨i, ?_⟩
    intro g hg
    rw [hs]
    exact (hpaid g hg).trans
      (sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun q _ _ => hv i q))
  · intro hthree
    have hn : x ∉ A i := fun hh => hi (h.unique i s _ hh hx)
    rw [hs, card_insert_of_notMem hn] at hthree
    exact ⟨i, A i, by rw [hs]; exact subset_insert _ _, by omega, hpaid⟩

theorem maximise [Fintype I] [Fintype G]
    (hv : ∀ i g, 0 ≤ v i g)
    (hw : ∀ i g, g ∈ C → v i g ≤ value v i (W i))
    (hne : ∃ A, Candidate v C W s A) :
    ∃ A, VacantMenu v C s A ∧ (∀ i, i ≠ s → value v i (W i) ≤ value v i (A i)) ∧
      ((A s).card = 3 → ∃ i Q, Q ⊆ A s ∧ Q.card = 2 ∧ ∀ g ∈ C, v i g ≤ value v i Q) := by
  classical
  let choices := univ.filter (Candidate v C W s)
  let score (D : I → Finset G) := ∑ i ∈ univ.erase s, value v i (D i)
  have hc : choices.Nonempty := by
    obtain ⟨A, ha⟩ := hne
    exact ⟨A, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨A, ha, hmax⟩ := exists_max_image choices score hc
  have h : Candidate v C W s A := (mem_filter.mp ha).2
  refine ⟨A, ⟨h.cover, h.unique, h.ordinary, h.missing.shape, ?_, ?_, h.witness⟩, h.floor, h.supported⟩
  · exact fun i hi g hg => (hw i g hg).trans (h.floor i hi)
  · intro i hi x hx
    by_contra hbad
    obtain ⟨B, hb, hgain, hstrict⟩ := improve h hv hw hi hx (lt_of_not_ge hbad)
    have hlt : score A < score B :=
      sum_lt_sum (fun j hj => hgain j (mem_erase.mp hj).1)
        ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩, hstrict⟩
    exact (not_lt_of_ge (hmax B (mem_filter.mpr ⟨mem_univ _, hb⟩))) hlt

end PairSelection

/-- One actual vacancy and an eligible missing packet. Every occupied
row retains the value of its original paid receipt. -/
theorem PaidFour.select_menu_supported [Fintype I] [Fintype G] {v : I → G → ℝ}
    {C : Finset G} {P : Finset I} {W : I → Finset G} (h : PaidFour v C P W)
    (hv : ∀ i g, 0 ≤ v i g) (hex : Fintype.card G = Fintype.card I + 5)
    {s : I} (hs : s ∈ P) :
    ∃ A, VacantMenu v C s A ∧ (∀ i, i ≠ s → value v i (W i) ≤ value v i (A i)) ∧
      ((A s).card = 3 → ∃ i Q, Q ⊆ A s ∧ Q.card = 2 ∧ ∀ g ∈ C, v i g ≤ value v i Q) :=
  PairSelection.maximise hv h.paid (PairSelection.start h hv hex hs)

theorem PaidFour.select_menu [Fintype I] [Fintype G] {v : I → G → ℝ}
    {C : Finset G} {P : Finset I} {W : I → Finset G} (h : PaidFour v C P W)
    (hv : ∀ i g, 0 ≤ v i g) (hex : Fintype.card G = Fintype.card I + 5)
    {s : I} (hs : s ∈ P) :
    ∃ A, VacantMenu v C s A ∧ (∀ i, i ≠ s → value v i (W i) ≤ value v i (A i)) := by
  obtain ⟨A, ha, hfloor, _⟩ := h.select_menu_supported hv hex hs
  exact ⟨A, ha, hfloor⟩

#print axioms PaidFour.select_menu_supported
#print axioms PairSelection.swap_except
#print axioms PairSelection.improve
#print axioms PairSelection.maximise
#print axioms PaidFour.select_menu
end EFXNPlusFive
