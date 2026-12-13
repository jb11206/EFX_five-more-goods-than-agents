import EFXNPlusFive.FreeSeed

/-!
# A common-bill terminal at the original vacancy

Maximise the sum of occupied receipts over seeds, allowing an
arbitrary new pair, but retaining the identical physical triple U.
Strictly desired pool heads are impossible by another sale. The pool
has a real witness at the common bill. Under injective subset prices
it strictly improves the old W somewhere, so the two-triple block
excludes any alternating side that could release U.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching

variable {I G : Type*} {v : I → G → ℝ} {C U : Finset G} {P E Z : Finset I}
  {s r : I} {A N W B : I → Finset G} {f : I → G} [DecidableEq G]

structure Ready (v : I → G → ℝ) (C : Finset G) (s : I) (N : I → Finset G)
    (U : Finset G) (r : I) (E : Finset I) (B : I → Finset G) :
    Prop extends Seed v C s N U r E B where
  sub : U ⊆ N s
  wanted : ∃ i, i ≠ s ∧ value v i (N i) < value v i U
  oldHeads : ∀ i, i ≠ s → ∀ g ∈ U, value v i (U.erase g) ≤ value v i (N i)
  paid : ∀ i, i ≠ s → Dual v C (B s) (B r) i (B i)

theorem Ready.released (a : Ready v C s N U r E B)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) :
    ∃ i, i ≠ s ∧ value v i (N i) ≤ value v i (B s) ∧ Dual v C (B s) (B r) i (B s) := by
  obtain ⟨J, hJ, _, ⟨i, hi, hj⟩, _⟩ := a.release
  have hn := hj.trans (value_mono_of_nonnegative v hv i hJ)
  refine ⟨i, hi, hn, fun g hg => (hf i hi g hg).trans hn,
    fun g _ => value_mono_of_nonnegative v hv i (erase_subset _ _), ?_⟩
  rw [a.persistent]
  exact fun g hg => (a.oldHeads i hi g hg).trans hn

theorem Ready.strict_pool (a : Ready v C s N U r E B)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i)) :
    ∃ i, i ≠ s ∧ value v i (N i) < value v i (B s) := by
  obtain ⟨J, hJ, h2, ⟨i, hi, hj⟩, _⟩ := a.release
  have hne : J ≠ B s := fun h => by rw [h, a.first.2] at h2; omega
  exact ⟨i, hi, hj.trans_lt (lt_of_le_of_ne (value_mono_of_nonnegative v hv i hJ)
    ((generic i).ne hne))⟩

variable [Fintype I] [DecidableEq I] [Fintype G]

theorem Chosen.ready_for (h : Chosen v C W s P N) (hv : ∀ i g, 0 ≤ v i g)
    (quiet : QuietFor v C s none) (quietU : QuietFor v C s (some U))
    (hf : Floor v C s N) (hU : U ⊆ N s) (h3 : U.card = 3)
    (wanted : ∃ i, i ≠ s ∧ value v i (N i) < value v i U) :
    ∃ r E B, Ready v C s N U r E B := by
  classical
  let all := univ.filter fun B => ∃ r E, Seed v C s N U r E B
  obtain ⟨r₀, E₀, B₀, b₀⟩ := h.seed_for hv quiet quietU hf hU h3 wanted
  have hne : all.Nonempty := ⟨B₀, mem_filter.mpr ⟨mem_univ _, r₀, E₀, b₀⟩⟩
  obtain ⟨B, hB, hmax⟩ := exists_max_image all
    (fun B => ∑ i ∈ univ.erase s, value v i (B i)) hne
  obtain ⟨r, E, b⟩ := (mem_filter.mp hB).2
  have heads (i : I) (hi : i ≠ s) (g : G) (hg : g ∈ U) :
      value v i (U.erase g) ≤ value v i (N i) :=
    h.pairs_for hv quiet hf i hi _ ((erase_subset _ _).trans hU) (by rw [card_erase_of_mem hg, h3])
  refine ⟨r, E, B, b, hU, wanted, heads, ?_⟩
  intro i hi
  refine ⟨hf.mono b.gain.1 i hi, ?_, ?_⟩
  · intro g hg
    by_contra hn
    have hc : ((B s).erase g).card = 2 := by rw [card_erase_of_mem hg, b.first.2]
    obtain ⟨r', E', A, a, gain⟩ := b.change_for hv quietU h hf heads (erase_subset _ _) hc
      ⟨i, hi, lt_of_not_ge hn⟩
    obtain ⟨j, hj, hlt⟩ := gain.2
    exact (hmax A (mem_filter.mpr ⟨mem_univ _, r', E', a⟩)).not_gt
      (sum_lt_sum (fun k hk => gain.1 k (mem_erase.mp hk).1)
        ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, hlt⟩)
  · rw [b.persistent]
    exact fun g hg => (heads i hi g hg).trans (b.gain.1 _ hi)

theorem Chosen.ready (h : Chosen v C W s P N) (hv : ∀ i g, 0 ≤ v i g)
    (quiet : Quiet v C s) (hf : Floor v C s N) (hU : U ⊆ N s) (h3 : U.card = 3)
    (wanted : ∃ i, i ≠ s ∧ value v i (N i) < value v i U) :
    ∃ r E B, Ready v C s N U r E B :=
  h.ready_for hv (quiet.localise none) (quiet.localise _) hf hU h3 wanted

theorem Ready.no_full (a : Ready v C s N U r E B)
    (hv : ∀ i g, 0 ≤ v i g) (no : ¬∃ m : OwnerMap I G, IsEFX v m) :
    ¬ Seats (dualSlots v C s r B) univ univ :=
  a.fails no (fun _ _ hm => a.guard hv (mem_dualSlots.mp hm))

theorem Ready.cut (a : Ready v C s N U r E B)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) :
    ∃ Z, Side (dualSlots v C s r B) s Z := by
  obtain ⟨i, _, _, hi⟩ := a.released hv hf
  exact side_of_failure (fun i hi => mem_dualSlots.mpr (a.paid i hi))
    ⟨i, mem_dualSlots.mpr hi⟩ (a.no_full hv no)

structure Terminal (v : I → G → ℝ) (C : Finset G) (s : I) (N : I → Finset G)
    (U : Finset G) (r : I) (E : Finset I) (B : I → Finset G) (Z : Finset I) :
    Prop extends Ready v C s N U r E B where
  side : Side (dualSlots v C s r B) s Z
  fixed : r ∈ Z.erase s

theorem Start.floor (a : Start v C f W s P N) : Floor v C s N :=
  fun i hi g hg => (a.old i g hg).trans (a.choice.floor _ hi)

theorem Start.terminal_of_ready (a : Start v C f W s P N)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (b : Ready v C s N U r E B) :
    ∃ Z, Terminal v C s N U r E B Z := by
  obtain ⟨Z, side⟩ := b.cut hv a.floor no
  refine ⟨Z, b, side, ?_⟩
  by_contra hn
  obtain ⟨i, hi, hlt⟩ := b.strict_pool hv generic
  obtain ⟨j, hj, hgt⟩ := b.wanted
  apply a.clean Z (B s) (B r)
  apply b.blocked hv a.rank.mark a.rank.top b.paid side hn
  · exact ⟨i, (a.choice.floor i hi).trans_lt hlt⟩
  · exact ⟨j, by rw [b.persistent]; exact (a.choice.floor j hj).trans_lt hgt⟩

theorem Start.terminal (a : Start v C f W s P N) (w : PaidThree v C E W)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i))
    (h8 : C.card = 8) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∃ U r E' B Z, Terminal v C s N U r E' B Z := by
  have quiet : Quiet v C s := quiet_of_rank w a.rank hv h8 no no4
  obtain ⟨i, hi, g, hg, hlt⟩ := a.wanted
  have h3 : ((N s).erase g).card = 3 := by rw [card_erase_of_mem hg, a.choice.quartet.1]
  obtain ⟨r, E', B, b⟩ := a.choice.ready hv quiet a.floor (erase_subset _ _) h3 ⟨i, hi, hlt⟩
  obtain ⟨Z, z⟩ := a.terminal_of_ready hv generic no b
  exact ⟨_, _, _, _, _, z⟩

#print axioms Chosen.ready
#print axioms Start.terminal
end EFXNPlusFive.FreeHole
