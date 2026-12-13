import EFXNPlusFive.MobileRepack

/-!
# Removing a head from the exterior triple

All slots except u are physical old receipts. Slot u can now be a
two-element head of its old triple. A one-vacancy Hall witness is
converted into an actual permutation and one definite head, not a
different head at each observer.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops

variable {I G : Type*} [DecidableEq I] [Fintype I]
  {v : I → G → ℝ} {C : Finset G} {k : G} {P Z Y : Finset I}
  {A : I → Finset G} {s u t : I} {f : I → G} {N : I → Finset I}

theorem permute_holes (_hs : s ∈ Z) (ht : t ∈ Z)
    (h : Seats N (Z.erase t) (Z.erase s)) :
    ∃ σ : Equiv.Perm I, σ t = s ∧ (∀ i ∉ Z, σ i = i) ∧
      ∀ i ∈ Z, i ≠ t → σ i ∈ N i := by
  classical
  obtain ⟨p, hp, he, him⟩ := h
  let b (i : I) := if hi : i ∈ Z.erase t then p ⟨i,hi⟩ else if i = t then s else i
  have hbt : b t = s := by simp [b]
  have hin (i : I) (hi : i ∈ Z.erase t) : b i = p ⟨i,hi⟩ := dite_eq_left hi
  have hout (i : I) (hi : i ∉ Z) : b i = i := by
    have hit : i ≠ t := fun e => hi (e.symm ▸ ht)
    simp [b, hit, hi]
  have hsur : Function.Surjective b := by
    intro j
    by_cases hj : j ∈ Z
    · by_cases hjs : j = s
      · exact ⟨t, hbt.trans hjs.symm⟩
      have hm : j ∈ Z.erase s := mem_erase.mpr ⟨hjs, hj⟩
      rw [← him] at hm
      obtain ⟨i, _, rfl⟩ := mem_image.mp hm
      exact ⟨i.1, hin _ i.2⟩
    · exact ⟨j, hout _ hj⟩
  let σ : Equiv.Perm I := Equiv.ofBijective b ⟨Finite.injective_iff_surjective.mpr hsur, hsur⟩
  refine ⟨σ, hbt, hout, ?_⟩
  intro i hi hit
  have hm := mem_erase.mpr ⟨hit, hi⟩
  change b i ∈ N i
  rw [hin i hm]
  exact he _

variable [DecidableEq G] [Fintype G]

noncomputable def shrinkSlots (v : I → G → ℝ) (C : Finset G) (k : G)
    (A : I → Finset G) (Z : Finset I) (s u i : I) : Finset I := by
  classical
  exact (Z.erase s).filter fun j =>
    if j = u then ∃ Q ⊆ A u, Q.card = 2 ∧ AtFloor v C k i Q
    else AtFloor v C k i (A j)

omit [Fintype G] [Fintype I] [DecidableEq G] in
theorem mem_shrinkSlots {i j : I} :
    j ∈ shrinkSlots v C k A Z s u i ↔ j ∈ Z.erase s ∧
      (if j = u then ∃ Q ⊆ A u, Q.card = 2 ∧ AtFloor v C k i Q
       else AtFloor v C k i (A j)) := by
  classical
  exact mem_filter

theorem Mobile.shrink_exit (a : Mobile v C k s P A)
    (rank : Rank v C f) (hv : ∀ i g, 0 ≤ v i g)
    (h8 : C.card = 8) (hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (hu : u ∈ P) (hp : ∀ i ∈ P, i ≠ u → (A i).card = 2)
    (hs : s ∈ Z) (huz : u ∈ Z) (ht : t ∈ Z)
    (hm : Seats (shrinkSlots v C k A Z s u) (Z.erase t) (Z.erase s)) : False := by
  classical
  obtain ⟨σ, hσt, hfix, he⟩ := permute_holes hs ht hm
  have hus : u ≠ s := fun h => a.hole (h ▸ hu)
  let j := σ.symm u
  have hj : σ j = u := σ.apply_symm_apply _
  have hjt : j ≠ t := fun h => hus (hj.symm.trans ((congrArg σ h).trans hσt))
  have hjz : j ∈ Z := by
    by_contra hn
    exact hn ((hj.symm.trans (hfix _ hn)) ▸ huz)
  have hq := (mem_shrinkSlots.mp (he j hjz hjt)).2
  rw [hj, ite_eq_left rfl] at hq
  obtain ⟨Q, hQu, hQc, hQp⟩ := hq
  let X (i : I) := if i = u then Q else A i
  have hsub (i : I) : X i ⊆ A i := by
    by_cases hi : i = u
    · subst i; simpa [X] using hQu
    · simp [X, hi]
  have hact (i : I) (hi : i ∈ P) : (X i).card = 2 ∧ X i ⊆ C := by
    refine ⟨?_, (hsub _).trans (a.active i hi).2⟩
    by_cases he : i = u
    · subst i; simpa [X] using hQc
    · simpa [X, he] using hp i hi he
  have hbare (i : I) (hi : i ∉ P) : ∃ g, g ∉ C ∧ X i = {g} := by
    have hn : i ≠ u := fun h => hi (h.symm ▸ hu)
    simpa [X, hn] using a.bare i hi
  have hf (i : I) (hit : i ≠ t) : AtFloor v C k i (X (σ i)) := by
    by_cases hi : σ i = u
    · have hij := σ.injective (hi.trans hj.symm)
      subst i
      simpa [X, hj] using hQp
    rw [show X (σ i) = A (σ i) from ite_eq_right hi]
    by_cases hiz : i ∈ Z
    · have h := (mem_shrinkSlots.mp (he i hiz hit)).2
      rwa [ite_eq_right hi] at h
    · rw [hfix i hiz]
      exact (a.paid i (fun he => hiz (he.symm ▸ hs))).1
  have hpre (i : I) : i ∈ P.map σ.symm.toEmbedding ↔ σ i ∈ P := by
    constructor
    · intro hi
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hi
      simpa using hl
    · exact fun hi => mem_map.mpr ⟨σ i, hi, σ.symm_apply_apply _⟩
  have hn : Mobile v C k t (P.map σ.symm.toEmbedding) (fun i => X (σ i)) := by
    refine ⟨by rw [card_map, a.three], by rw [hpre, hσt]; exact a.hole, a.extra, ?_,
      fun i hi => ⟨(hact _ ((hpre i).1 hi)).1.ge, (hact _ ((hpre i).1 hi)).2⟩,
      fun i hi => hbare _ (fun hh => hi ((hpre i).2 hh)), ?_, ?_, ?_⟩
    · rw [hσt]
      simpa [X, Ne.symm hus] using a.miss
    · intro g hg
      obtain ⟨i, hi⟩ := a.outside g hg
      have hiu : i ≠ u := fun h => hg ((a.active u hu).2 (h ▸ hi))
      exact ⟨σ.symm i, by simpa [X, hiu] using hi⟩
    · exact fun i l g hi hl => σ.injective (a.unique _ _ _ (hsub _ hi) (hsub _ hl))
    · intro i hit
      refine ⟨hf i hit, ?_⟩
      intro l g hg
      by_cases hl : σ l ∈ P
      · have h1 : ((X (σ l)).erase g).card = 1 := by
          rw [card_erase_of_mem hg, (hact _ hl).1]
        obtain ⟨x, hx⟩ := card_eq_one.mp h1
        have hxc := (hact _ hl).2 (mem_of_mem_erase
          (show x ∈ (X (σ l)).erase g by rw [hx]; exact mem_singleton_self _))
        simpa [hx, value] using (hf i hit).1 x hxc
      · obtain ⟨x, _, hx⟩ := hbare _ hl
        change g ∈ X (σ l) at hg
        rw [hx, mem_singleton] at hg
        simp only [hx, hg, erase_singleton]
        simpa [value] using value_nonnegative v hv i (X (σ i))
  exact hn.pairs_exit rank hv h8 hw no no4 (fun i hi => (hact _ ((hpre i).1 hi)).1)


#print axioms Mobile.shrink_exit

end EFXNPlusFive.FreeHole
