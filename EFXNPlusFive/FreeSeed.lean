import EFXNPlusFive.FreePairHeads

/-!
# A persistent first triple and a real last release

Once the initial maximum has a wanted triple U, keep U as a whole
physical packet. A strict sale of a pair in the remaining stock must
preserve U, since dropping U would restore a better two-pair placement.
The predecessor pair in the new pool has an actual occupied witness at
the pre-creation prices.
-/

namespace EFXNPlusFive.FreeHole
open Finset

variable {I G : Type*} {v : I → G → ℝ} {C J U : Finset G} {P E E' : Finset I}
  {s r u : I} {A N W X B : I → Finset G} {σ : Equiv.Perm I}

structure Seed (v : I → G → ℝ) (C : Finset G) (s : I) (N : I → Finset G)
    (U : Finset G) (r : I) (E : Finset I) (B : I → Finset G) :
    Prop extends Double C s r E B where
  persistent : B r = U
  gain : Improves v s N B
  release : ∃ J ⊆ B s, J.card = 2 ∧
    (∃ i, i ≠ s ∧ value v i (N i) ≤ value v i J) ∧
    ∀ i, i ≠ s → value v i J ≤ value v i (B i)

variable [DecidableEq I] [Fintype I] [DecidableEq G]

theorem Trial.keep (a : Trial C s E A X)
    (hv : ∀ i g, 0 ≤ v i g) (quiet : QuietFor v C s (some (X u)))
    (h : Chosen v C W s P N) (hf : Floor v C s N)
    (weak : ∀ i, i ≠ s → value v i (N i) ≤ value v i (A i))
    (hu : u ∈ E) (hu3 : (X u).card = 3) (hp : ∀ j ∈ E, j ≠ u → (X j).card = 2)
    (h1 : (A s).card - (X s).card = 1)
    (heads : ∀ i, i ≠ s → ∀ g ∈ X u, value v i ((X u).erase g) ≤ value v i (N i))
    (wanted : ∃ i, i ≠ s ∧ value v i (A i) < value v i (X s)) :
    ∃ r E' B, Seed v C s N (X u) r E' B ∧ Improves v s A B := by
  have big (i : I) (hi : i ≠ s) (j : I) (hj : j ∈ E) (hc : (X j).card = 3) :
      ∀ g ∈ X j, value v i ((X j).erase g) ≤ value v i (A i) := by
    have he : j = u := by_contra (fun hn => by have := hp j hj hn; omega)
    subst j
    exact fun g hg => (heads i hi g hg).trans (weak _ hi)
  obtain ⟨E', B, σ, b⟩ := a.trade hv quiet ⟨u, hu, rfl, hu3, hp⟩ (hf.mono weak) big wanted
  have hsu : σ s ≠ u := by
    intro hs
    apply b.not_quartet a hv h hf weak wanted
    · rw [b.count, hs, hu3, h1]
    · intro j hj hjs
      rw [b.off _ hjs]
      exact hp _ ((b.mark _).1 hj) (fun e => hjs (σ.injective (e.trans hs.symm)))
  let r := σ.symm u
  have hr : σ r = u := σ.apply_symm_apply _
  have hrs : r ≠ s := fun e => hsu ((congrArg σ e.symm).trans hr)
  have hrE : r ∈ E' := (b.mark r).2 (by rwa [hr])
  have hBr : B r = X u := by rw [b.off _ hrs, hr]
  have hp2 := hp _ b.omit hsu
  have hd : Double C s r E' B := by
    refine ⟨b.toActive, Ne.symm hrs, ⟨b.hole, by rw [b.count, hp2, h1]⟩,
      ⟨hrE, by rwa [hBr]⟩, ?_⟩
    intro j hj hjs hjr
    rw [b.off _ hjs]
    exact hp _ ((b.mark _).1 hj) (fun e => hjr (σ.injective (e.trans hr.symm)))
  have hg : Improves v s N B := by
    obtain ⟨i, hi, hlt⟩ := b.gain.2
    exact ⟨fun j hj => (weak j hj).trans (b.gain.1 j hj), i, hi, (weak i hi).trans_lt hlt⟩
  refine ⟨r, E', B, ⟨hd, hBr, hg, X (σ s), b.stock, hp2, ?_, b.bought⟩, b.gain⟩
  by_cases hs : σ s = s
  · obtain ⟨i, hi, hlt⟩ := wanted
    exact ⟨i, hi, by rw [hs]; exact (weak i hi).trans hlt.le⟩
  exact ⟨σ s, hs, by rw [a.same _ hs]; exact weak _ hs⟩

theorem Chosen.seed_for (h : Chosen v C W s P N)
    (hv : ∀ i g, 0 ≤ v i g) (quiet : QuietFor v C s none)
    (quietU : QuietFor v C s (some U)) (hf : Floor v C s N)
    (hU : U ⊆ N s) (hc : U.card = 3)
    (wanted : ∃ i, i ≠ s ∧ value v i (N i) < value v i U) :
    ∃ r E B, Seed v C s N U r E B := by
  have a := h.toInventory.trial hU (Or.inr hc)
  have hp (j : I) (hj : j ∈ insert s P) (hjs : j ≠ s) :
      (offer s N U j).card = 2 := by
    rw [offer_off _ hjs]
    exact (h.pair j ((mem_insert.mp hj).resolve_left hjs)).1
  have heads (i : I) (hi : i ≠ s) (g : G) (hg : g ∈ U) :
      value v i (U.erase g) ≤ value v i (N i) :=
    h.pairs_for hv quiet hf i hi _ ((erase_subset _ _).trans hU) (by rw [card_erase_of_mem hg, hc])
  obtain ⟨r, E, B, hb, _⟩ := a.keep (u := s) hv (by rw [offer_here]; exact quietU) h hf (fun _ _ => le_rfl)
    (mem_insert_self _ _) (by rwa [offer_here]) hp (by rw [offer_here, h.quartet.1, hc])
    (by rwa [offer_here]) (by rwa [offer_here])
  rw [offer_here] at hb
  exact ⟨r, E, B, hb⟩

theorem Seed.change_for (b : Seed v C s N U r E A)
    (hv : ∀ i g, 0 ≤ v i g) (quiet : QuietFor v C s (some U))
    (h : Chosen v C W s P N) (hf : Floor v C s N)
    (heads : ∀ i, i ≠ s → ∀ g ∈ U, value v i (U.erase g) ≤ value v i (N i))
    (hJ : J ⊆ A s) (hc : J.card = 2)
    (wanted : ∃ i, i ≠ s ∧ value v i (A i) < value v i J) :
    ∃ r' E' B, Seed v C s N U r' E' B ∧ Improves v s A B := by
  let X := offer s A J
  have hX : X r = U := (offer_off _ (Ne.symm b.distinct)).trans b.persistent
  have h3 : (X r).card = 3 := by rw [hX, ← b.persistent]; exact b.second.2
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
  have hm := a.keep (u := r) hv (by rwa [hX]) h hf b.gain.1 b.second.1 h3 hp
    (by unfold X; rw [offer_here, b.first.2, hc]) (by rwa [hX])
    (by unfold X; rwa [offer_here])
  rwa [hX] at hm

#print axioms Trial.keep
theorem Chosen.seed (h : Chosen v C W s P N)
    (hv : ∀ i g, 0 ≤ v i g) (quiet : Quiet v C s) (hf : Floor v C s N)
    (hU : U ⊆ N s) (hc : U.card = 3)
    (wanted : ∃ i, i ≠ s ∧ value v i (N i) < value v i U) :
    ∃ r E B, Seed v C s N U r E B :=
  h.seed_for hv (quiet.localise none) (quiet.localise _) hf hU hc wanted

theorem Seed.change (b : Seed v C s N U r E A)
    (hv : ∀ i g, 0 ≤ v i g) (quiet : Quiet v C s)
    (h : Chosen v C W s P N) (hf : Floor v C s N)
    (heads : ∀ i, i ≠ s → ∀ g ∈ U, value v i (U.erase g) ≤ value v i (N i))
    (hJ : J ⊆ A s) (hc : J.card = 2)
    (wanted : ∃ i, i ≠ s ∧ value v i (A i) < value v i J) :
    ∃ r' E' B, Seed v C s N U r' E' B ∧ Improves v s A B :=
  b.change_for hv (quiet.localise _) h hf heads hJ hc wanted

#print axioms Chosen.seed
#print axioms Seed.change
end EFXNPlusFive.FreeHole
