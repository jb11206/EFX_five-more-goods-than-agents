import EFXNPlusFive.InnerSearch

/-!
# The failed inner search saves a pad

Keep all old pure seats of the failed side; its eligible pure labels
are exactly those seats. Extend the matching by top atoms. There is an
actual exterior pair to release, after which the available physical
stock contains the selected matching, all its mates and a spare atom.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U : Finset G} {P Z Y : Finset I}
  {s e : I} {N : I → Finset G} {f : I → G} {d : G}
  [DecidableEq G] [DecidableEq I] [Fintype G]

def ShutInner (v : I → G → ℝ) (C U : Finset G) (s : I) (N : I → Finset G) (Y : Finset I) :=
  ∀ i ∈ Y, ∀ j, (∀ g ∈ C, v i g ≤ value v i (offer s N U j)) → j ∈ Y.erase s

theorem Inner.old_pure (a : Inner v C U s P Z N) (closed : ShutInner v C U s N Y) :
    Seats (eligible v C) (Y.erase s \ P) (Y.biUnion (eligible v C)) := by
  let R := Y.erase s \ P
  have hr (i : ↥R) := mem_erase.mp (mem_sdiff.mp i.2).1
  have hx (i : ↥R) := a.bare i.1 (hr i).1 (mem_sdiff.mp i.2).2
  let b (i : ↥R) := (hx i).choose
  have hb (i : ↥R) : b i ∉ C ∧ N i.1 = {b i} := (hx i).choose_spec
  have hm (i : ↥R) : b i ∈ N i.1 := by rw [(hb i).2]; exact mem_singleton_self _
  have he (i : ↥R) : b i ∈ eligible v C i.1 :=
    mem_eligible.mpr ⟨(hb i).1, fun g hg => by
      simpa [value, (hb i).2] using (a.paid _ (hr i).1).1 g hg⟩
  refine ⟨b, fun i j h => Subtype.ext (a.unique _ _ _ (hm i) (h.symm ▸ hm j)), he, ?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨i.1, (hr i).2, he i⟩
  · intro h
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp h
    obtain ⟨hxc, hcost⟩ := mem_eligible.mp hxj
    obtain ⟨i, hi⟩ := a.cover x
    have his : i ≠ s := fun h => hxc (a.quartet.2 (h ▸ hi))
    have hip : i ∉ P := fun h => hxc ((a.pair _ h).2 hi)
    have hiy : i ∈ Y.erase s := by
      apply closed j hj
      rw [offer_off _ his]
      obtain ⟨q, _, hq⟩ := a.bare i his hip
      have hix : x = q := mem_singleton.mp (hq ▸ hi)
      rw [hq]
      exact fun g hg => by simpa [value, hix] using hcost g hg
    let z : ↥R := ⟨i, mem_sdiff.mpr ⟨hiy, hip⟩⟩
    have heq : x = b z := mem_singleton.mp (show x ∈ ({b z} : Finset G) from (hb z).2 ▸ hi)
    exact mem_image.mpr ⟨z, mem_attach _ _, heq.symm⟩

theorem Inner.eligible_index (a : Inner v C U s P Z N) (closed : ShutInner v C U s N Y)
    {x : G} (hx : x ∈ Y.biUnion (eligible v C)) : x ∈ (Y.erase s).biUnion N := by
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
  obtain ⟨hxc, hcost⟩ := mem_eligible.mp hxi
  obtain ⟨j, hj⟩ := a.cover x
  have hjs : j ≠ s := fun h => hxc (a.quartet.2 (h ▸ hj))
  have hjp : j ∉ P := fun h => hxc ((a.pair _ h).2 hj)
  obtain ⟨g, _, hg⟩ := a.bare j hjs hjp
  have hq : x = g := mem_singleton.mp (hg ▸ hj)
  have hjy : j ∈ Y.erase s := closed i hi j (fun l hl => by
    rw [offer_off _ hjs, hg]; simpa [value, hq] using hcost l hl)
  exact mem_biUnion.mpr ⟨j, hjy, hj⟩

theorem Inner.low (a : Inner v C U s P Z N) (hv : ∀ i g, 0 ≤ v i g)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hs : s ∈ Y) (closed : ShutInner v C U s N Y)
    (cov : ∀ i ∈ Y, ∀ D, (∀ g ∈ C, v i g ≤ value v i D) → Covers v C U i D)
    (hm : MatchOn (withTop (eligible v C) f) Y)
    (hd : N s = insert d U) (he : e ∈ P) (hey : e ∉ Y) :
    let L := insert d ((insert e (Y.erase s)).biUnion N)
    ∃ p ∈ L, p ∈ C ∧ Filled v C U Y (L.erase p) := by
  classical
  let R := insert e (Y.erase s)
  let L := insert d (R.biUnion N)
  let T := Y.biUnion (eligible v C)
  have hdN : d ∈ N s := by rw [hd]; exact mem_insert_self _ _
  have hsub : T ⊆ L :=
    fun _ hx => mem_insert_of_mem (biUnion_subset_biUnion_of_subset_left N
      (subset_insert _ _) (a.eligible_index closed hx))
  have hn : s ∉ R := by
    intro h
    exact (mem_insert.mp h).elim (fun heq => a.hole (heq.symm ▸ he)) (notMem_erase _ _)
  have hdn : d ∉ R.biUnion N := by
    intro h
    obtain ⟨i, hi, hdi⟩ := mem_biUnion.mp h
    exact hn ((a.unique _ _ _ hdi hdN) ▸ hi)
  have hneigh : Y.biUnion (withTop (eligible v C) f) ⊆ L := by
    rw [neighbours_withTop]
    refine union_subset hsub (image_subset_iff.mpr ?_)
    intro i hi
    obtain ⟨j, hj⟩ := a.cover (f i)
    by_cases hjs : j = s
    · subst j
      rw [hd, mem_insert] at hj
      rcases hj with hj | hj
      · rw [hj]; exact mem_insert_self _ _
      have hm := closed i hi s (fun g hg => by
        rw [offer_here]
        exact (ht i g hg).trans (single_le_sum (fun x _ => hv i x) hj))
      exact (notMem_erase _ _ hm).elim
    have hjy := closed i hi j (fun g hg => by
      rw [offer_off _ hjs]
      exact (ht i g hg).trans (single_le_sum (fun x _ => hv i x) hj))
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨j, mem_insert_of_mem hjy, hj⟩)
  have hC (x : G) (hx : x ∈ L) (hnt : x ∉ T) : x ∈ C := by
    rcases mem_insert.mp hx with h | h
    · exact a.quartet.2 (h.symm ▸ hdN)
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp h
    rcases mem_insert.mp hj with rfl | hj
    · exact (a.pair _ he).2 hxj
    by_cases hjp : j ∈ P
    · exact (a.pair _ hjp).2 hxj
    obtain ⟨g, hg, hgj⟩ := a.bare j (mem_erase.mp hj).1 hjp
    rw [hgj, mem_singleton] at hxj
    subst x
    exact (hnt (mem_biUnion.mpr ⟨j, mem_of_mem_erase hj,
      mem_eligible.mpr ⟨hg, fun y hy => by simpa [value, hgj] using (a.paid j (mem_erase.mp hj).1).1 y hy⟩⟩)).elim
  have hpure := a.old_pure closed
  have hcount : L.card + T.card = 2 * Y.card + 1 := by
    have htwo (i : I) (hi : i ∈ Y.erase s ∩ P) : (N i).card = 2 :=
      (a.pair _ (mem_inter.mp hi).2).1
    have hone (i : I) (hi : i ∈ Y.erase s \ P) : (N i).card = 1 := by
      obtain ⟨_, _, h⟩ := a.bare i (mem_erase.mp (mem_sdiff.mp hi).1).1 (mem_sdiff.mp hi).2
      rw [h, card_singleton]
    have hsum : ∑ j ∈ Y.erase s, (N j).card =
        (Y.erase s \ P).card + 2 * (Y.erase s ∩ P).card := by
      calc
        _ = (∑ j ∈ Y.erase s \ P, (N j).card) + ∑ j ∈ Y.erase s ∩ P, (N j).card := by
          rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
        _ = _ := by rw [sum_eq_card_nsmul hone, sum_eq_card_nsmul htwo]; simp [Nat.mul_comm]
    have hen : e ∉ Y.erase s := fun h => hey (mem_of_mem_erase h)
    have hc := card_sdiff_add_card_inter (Y.erase s) P
    have hs' := card_erase_add_one hs
    have htc : (Y.erase s \ P).card = T.card := hpure.card_eq
    unfold L
    rw [card_insert_of_notMem hdn, card_biUnion (a.active.disjoint R)]
    unfold R
    rw [sum_insert hen, (a.pair e he).1, hsum]
    omega
  have hs0 : Seats (withTop (eligible v C) f) (Y.erase s \ P) T := by
    obtain ⟨p, hp, he, hi⟩ := hpure
    exact ⟨p, hp, fun i => mem_insert_of_mem (he i), hi⟩
  obtain ⟨Q, htq, hq⟩ := hm.extend_seats hs0 (sdiff_subset.trans (erase_subset s Y))
  have hql := hq.packets_subset.trans hneigh
  have hqc := hq.card_eq
  have htc := card_le_card htq
  obtain ⟨p, hp, hnq⟩ := exists_mem_notMem_of_card_lt_card (show Q.card < L.card by omega)
  refine ⟨p, hp, hC _ hp (fun h => hnq (htq h)), ?_⟩
  apply pair_fill hv hf ht hq (subset_erase.mpr ⟨hql, hnq⟩) _ htq _ cov
  · change (L.erase p).card + T.card = 2 * Y.card
    rw [card_erase_of_mem hp]
    omega
  · intro j D h x hx
    exact h.1 _ (hC x (mem_of_mem_erase (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2)

#print axioms Inner.low
end EFXNPlusFive.FreeHole
