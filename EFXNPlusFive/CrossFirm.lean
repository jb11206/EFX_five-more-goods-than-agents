import EFXNPlusFive.CrossDirect

/-!
# Retain the full strength of the seed maximum

This is a global maximum over physical seeds with the same U, not a
maximisation merely along a chosen list of pair switches. Any strictly
better placement retaining U has all pool heads paid: a wanted pair
would create a still better seed. Consequently *any* pair in its pool
that pays an occupied old receipt, or pays U at the vacancy, rules it
out. The first case gives the missing seed witness; the second completes.
-/

namespace EFXNPlusFive.FreeHole
open Finset Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J : Finset G} {P E Z : Finset I}
  {s r e p q t i : I} {N W B A : I → Finset G} {f : I → G}
  [DecidableEq G] [DecidableEq I] [Fintype I]

def Firm (v : I → G → ℝ) (C : Finset G) (s : I) (N : I → Finset G)
    (U : Finset G) (B : I → Finset G) : Prop :=
  ∀ {r E A}, Seed v C s N U r E A → ¬ Improves v s B A

theorem Double.sell (b : Double C s r E A) (hold : A r = U)
    (weak : ∀ i, i ≠ s → value v i (N i) ≤ value v i (A i))
    (hv : ∀ i g, 0 ≤ v i g) (quiet : QuietFor v C s (some U))
    (h : Chosen v C W s P N) (hf : Floor v C s N)
    (heads : ∀ i, i ≠ s → ∀ g ∈ U, value v i (U.erase g) ≤ value v i (N i))
    (hJ : J ⊆ A s) (hc : J.card = 2)
    (wanted : ∃ i, i ≠ s ∧ value v i (A i) < value v i J) :
    ∃ r' E' B, Seed v C s N U r' E' B ∧ Improves v s A B := by
  let X := offer s A J
  have hX : X r = U := (offer_off _ (Ne.symm b.distinct)).trans hold
  have h3 : (X r).card = 3 := by rw [hX, ← hold]; exact b.second.2
  have hp (j : I) (hj : j ∈ E) (hjr : j ≠ r) : (X j).card = 2 := by
    by_cases hjs : j = s
    · subst j; simpa [X] using hc
    unfold X
    rw [offer_off _ hjs]
    exact b.pair j hj hjs hjr
  have a : Trial C s E A X := by
    refine ⟨b.toActive, b.first.1, by simpa [X] using hJ, offer_off, ?_⟩
    intro i hi
    by_cases hir : i = r
    · subst i; exact Or.inr ⟨h3, hp⟩
    · exact Or.inl (hp i hi hir)
  have hm := a.keep (u := r) hv (by rwa [hX]) h hf weak b.second.1 h3 hp
    (by unfold X; rw [offer_here, b.first.2, hc]) (by rwa [hX])
    (by unfold X; rwa [offer_here])
  rwa [hX] at hm


theorem Firm.all_pairs (firm : Firm v C s N U B) (b : Double C s r E A)
    (hold : A r = U) (old : Improves v s N B)
    (weak : ∀ i, i ≠ s → value v i (B i) ≤ value v i (A i))
    (hv : ∀ i g, 0 ≤ v i g) (quiet : QuietFor v C s (some U))
    (h : Chosen v C W s P N) (hf : Floor v C s N)
    (heads : ∀ i, i ≠ s → ∀ g ∈ U, value v i (U.erase g) ≤ value v i (N i))
    (i : I) (hi : i ≠ s) (J : Finset G) (hJ : J ⊆ A s) (hc : J.card = 2) :
    value v i J ≤ value v i (A i) := by
  by_contra hn
  obtain ⟨r', E', X, x, gain⟩ :=
    b.sell hold (fun j hj => (old.1 j hj).trans (weak j hj)) hv quiet h hf heads hJ hc
      ⟨i, hi, lt_of_not_ge hn⟩
  obtain ⟨j, hj, hlt⟩ := gain.2
  exact firm x ⟨fun k hk => (weak k hk).trans (gain.1 k hk), j, hj, (weak j hj).trans_lt hlt⟩

variable [Fintype G]

theorem Firm.no_gain (firm : Firm v C s N U B) (b : Double C s r E A)
    (hold : A r = U) (old : Improves v s N B) (gain : Improves v s B A)
    (hv : ∀ i g, 0 ≤ v i g) (quiet : QuietFor v C s (some U))
    (h : Chosen v C W s P N) (hf : Floor v C s N)
    (heads : ∀ i, i ≠ s → ∀ g ∈ U, value v i (U.erase g) ≤ value v i (N i))
    (hu : Covers v C U s U) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (hJ : J ⊆ A s) (hc : J.card = 2) (price : value v i (offer s N U i) ≤ value v i J) :
    False := by
  have paid := firm.all_pairs b hold old gain.1 hv quiet h hf heads
  by_cases his : i = s
  · subst i; rw [offer_here] at price
    have hle := price.trans (value_mono_of_nonnegative v hv s hJ)
    apply no
    apply exists_efx_of_bundles v A b.cover b.unique
    intro j k g hg
    apply b.guard hv _ k g hg
    by_cases hjs : j = s
    · subst j
      refine ⟨fun x hx => (hu.1 x hx).trans hle,
        fun _ _ => value_mono_of_nonnegative v hv s (erase_subset _ _), ?_⟩
      rw [hold]
      exact fun x hx => (hu.2 x hx).trans hle
    have hj := (old.trans gain).1 j hjs
    refine ⟨fun x hx => (hf j hjs x hx).trans hj, ?_, ?_⟩
    · intro x hx
      exact paid j hjs _ (erase_subset _ _) (by rw [card_erase_of_mem hx, b.first.2])
    · rw [hold]
      exact fun x hx => (heads j hjs _ hx).trans hj
  rw [offer_off _ his] at price
  exact firm (show Seed v C s N U r E A from
    ⟨b, hold, old.trans gain, J, hJ, hc, ⟨i, his, price⟩, fun j hj => paid j hj J hJ hc⟩) gain

theorem Chosen.best (h : Chosen v C W s P N) (hv : ∀ i g, 0 ≤ v i g)
    (quiet : QuietFor v C s none) (quietU : QuietFor v C s (some U))
    (hf : Floor v C s N) (hU : U ⊆ N s) (h3 : U.card = 3)
    (wanted : ∃ i, i ≠ s ∧ value v i (N i) < value v i U) :
    ∃ r E B, Ready v C s N U r E B ∧ Firm v C s N U B := by
  classical
  let all := univ.filter fun B => ∃ r E, Seed v C s N U r E B
  obtain ⟨r₀, E₀, B₀, b₀⟩ := h.seed_for hv quiet quietU hf hU h3 wanted
  have hne : all.Nonempty := ⟨B₀, mem_filter.mpr ⟨mem_univ _, r₀, E₀, b₀⟩⟩
  obtain ⟨B, hB, hmax⟩ := exists_max_image all
    (fun B => ∑ i ∈ univ.erase s, value v i (B i)) hne
  obtain ⟨r, E, b⟩ := (mem_filter.mp hB).2
  have firm : Firm v C s N U B := by
    intro r' E' A a gain
    obtain ⟨j, hj, hlt⟩ := gain.2
    exact (hmax A (mem_filter.mpr ⟨mem_univ _, r', E', a⟩)).not_gt
      (sum_lt_sum (fun k hk => gain.1 k (mem_erase.mp hk).1)
        ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, hlt⟩)
  have heads (i : I) (hi : i ≠ s) (g : G) (hg : g ∈ U) :
      value v i (U.erase g) ≤ value v i (N i) :=
    h.pairs_for hv quiet hf i hi _ ((erase_subset _ _).trans hU) (by rw [card_erase_of_mem hg, h3])
  refine ⟨r, E, B, ⟨b, hU, wanted, heads, ?_⟩, firm⟩
  intro i hi
  refine ⟨hf.mono b.gain.1 i hi, ?_, ?_⟩
  · intro g hg
    exact firm.all_pairs b.toDouble b.persistent b.gain (fun _ _ => le_rfl)
      hv quietU h hf heads i hi _ (erase_subset _ _) (by rw [card_erase_of_mem hg, b.first.2])
  · rw [b.persistent]
    exact fun g hg => (heads i hi g hg).trans (b.gain.1 _ hi)

#print axioms Firm.no_gain
#print axioms Chosen.best
end EFXNPlusFive.FreeHole
