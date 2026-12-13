import EFXNPlusFive.FreeTrade

/-!
# Pair heads of the initial quartet

Offering a strictly desired pair to the occupied rows cannot leave a
pure label out. Restoring the two residual goods to the omitted pair
yields a new qualified quartet, contradicting the initial maximum.
-/

namespace EFXNPlusFive.FreeHole
open Finset

variable {I G : Type*} {v : I → G → ℝ} {C J : Finset G} {P E E' : Finset I}
  {s : I} {A N W X B : I → Finset G} {σ : Equiv.Perm I}

def Floor (v : I → G → ℝ) (C : Finset G) (s : I) (N : I → Finset G) :=
  ∀ i, i ≠ s → ∀ g ∈ C, v i g ≤ value v i (N i)

theorem Floor.mono (h : Floor v C s N)
    (hN : ∀ i, i ≠ s → value v i (N i) ≤ value v i (A i)) : Floor v C s A :=
  fun i hi g hg => (h i hi g hg).trans (hN _ hi)

variable [DecidableEq I]

def offer (s : I) (A : I → Finset G) (J : Finset G) (i : I) : Finset G :=
  if i = s then J else A i

@[simp] theorem offer_here : offer s A J s = J := ite_eq_left rfl

theorem offer_off (i : I) (hi : i ≠ s) : offer s A J i = A i := ite_eq_right hi

theorem Inventory.trial (a : Inventory C s P A) (hJ : J ⊆ A s)
    (hc : J.card = 2 ∨ J.card = 3) : Trial C s (insert s P) A (offer s A J) := by
  refine ⟨a.active, mem_insert_self _ _, by simpa using hJ, offer_off, ?_⟩
  intro i hi
  by_cases his : i = s
  · subst i
    rw [offer_here]
    rcases hc with hc | hc
    · exact Or.inl hc
    refine Or.inr ⟨hc, ?_⟩
    intro j hj hjs
    rw [offer_off j hjs]
    exact (a.pair _ ((mem_insert.mp hj).resolve_left hjs)).1
  · left
    rw [offer_off i his]
    exact (a.pair _ ((mem_insert.mp hi).resolve_left his)).1

variable [Fintype I]

theorem Trade.not_quartet (a : Trial C s E A X) (b : Trade v C s E A X E' B σ)
    (hv : ∀ i g, 0 ≤ v i g) (h : Chosen v C W s P N) (hf : Floor v C s N)
    (weak : ∀ i, i ≠ s → value v i (N i) ≤ value v i (A i))
    (wanted : ∃ i, i ≠ s ∧ value v i (A i) < value v i (X s))
    (h4 : (B s).card = 4) (hp : ∀ j ∈ E', j ≠ s → (B j).card = 2) : False := by
  have hwit : ∃ i, i ≠ s ∧ value v i (N i) ≤ value v i (X (σ s)) := by
    by_cases hs : σ s = s
    · obtain ⟨i, hi, hlt⟩ := wanted
      rw [hs]
      exact ⟨i, hi, (weak i hi).trans hlt.le⟩
    exact ⟨σ s, hs, by rw [a.same _ hs]; exact weak _ hs⟩
  obtain ⟨j, hj, hjw⟩ := hwit
  have gain (i : I) (hi : i ≠ s) := (weak i hi).trans (b.gain.1 i hi)
  have hb : Qualified v C W s (E'.erase s) B := by
    refine ⟨⟨by rw [card_erase_of_mem b.hole, b.three], notMem_erase _ _,
      ⟨h4, b.inside _ b.hole⟩,
      fun i hi => ⟨hp i (mem_erase.mp hi).2 (mem_erase.mp hi).1,
        b.inside _ (mem_erase.mp hi).2⟩,
      fun i hi hn => b.bare i (fun hm => hn (mem_erase.mpr ⟨hi, hm⟩)),
      b.cover, b.unique⟩, ⟨j, ?_⟩, fun i hi => (h.floor _ hi).trans (gain _ hi)⟩
    exact fun g hg => (hf j hj g hg).trans (hjw.trans (value_mono_of_nonnegative v hv j b.stock))
  obtain ⟨i, hi, hlt⟩ := b.gain.2
  exact h.no_improve hb gain hi ((weak i hi).trans_lt hlt)

variable [DecidableEq G]

theorem Chosen.pairs_for (h : Chosen v C W s P N) (hv : ∀ i g, 0 ≤ v i g)
    (quiet : QuietFor v C s none) (hf : Floor v C s N)
    (i : I) (hi : i ≠ s) (J : Finset G) (hJ : J ⊆ N s) (hc : J.card = 2) :
    value v i J ≤ value v i (N i) := by
  by_contra hn
  have a := h.toInventory.trial hJ (Or.inl hc)
  have two (j : I) (hj : j ∈ insert s P) : (offer s N J j).card = 2 := by
    by_cases hjs : j = s
    · subst j; rwa [offer_here]
    rw [offer_off _ hjs]
    exact (h.pair _ ((mem_insert.mp hj).resolve_left hjs)).1
  have hw : ∃ j, j ≠ s ∧ value v j (N j) < value v j (offer s N J s) :=
    ⟨i, hi, by rw [offer_here]; exact lt_of_not_ge hn⟩
  obtain ⟨E', B, σ, b⟩ := a.trade hv quiet two hf
    (fun _ _ j hj h3 => by have := two j hj; omega) hw
  apply b.not_quartet a hv h hf (fun _ _ => le_rfl) hw
  · rw [b.count, two _ b.omit, h.quartet.1, offer_here, hc]
  · intro j hj hjs
    rw [b.off _ hjs]
    exact two _ ((b.mark _).1 hj)

theorem Chosen.pairs (h : Chosen v C W s P N) (hv : ∀ i g, 0 ≤ v i g)
    (quiet : Quiet v C s) (hf : Floor v C s N)
    (i : I) (hi : i ≠ s) (J : Finset G) (hJ : J ⊆ N s) (hc : J.card = 2) :
    value v i J ≤ value v i (N i) :=
  h.pairs_for hv (quiet.localise none) hf i hi J hJ hc

#print axioms Trade.not_quartet
#print axioms Chosen.pairs
end EFXNPlusFive.FreeHole
