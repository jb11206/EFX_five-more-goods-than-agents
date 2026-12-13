import EFXNPlusFive.CrossFirm

/-!
# A non-trivial suffix in both crossing orientations

Swap b out of x+b for the off-arm atom m. The new pool contains b+ℓ,
the opposite arm, and the current U remains physically unchanged.
A strict improvement at the pair seat is therefore impossible by the
global seed maximum. If the pair stayed at the entry it would be the
original spare b=d, with the old right pair ℓ+m at this very row.
The old return b+ℓ then gives b<m, a contradiction.
-/

namespace EFXNPlusFive.FreeHole
open Finset Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J L : Finset G} {P E Z : Finset I}
  {s t r e p q i j α : I} {N W B X : I → Finset G} {f : I → G} {d x y b l m : G}
  [DecidableEq G] [DecidableEq I] [Fintype I]

theorem Cross.swap_stock (a : Cross v C s N U r E B Z e)
    (hb : b ∈ B e) (hm : m ∈ B s) :
    let A (i : I) := (B i).map (Equiv.swap b m).toEmbedding
    Double C s r E A ∧ A r = U ∧ ∀ i, i ≠ s → i ≠ e → A i = B i := by
  let τ := Equiv.swap b m
  let A (i : I) := (B i).map τ.toEmbedding
  have unchanged (i : I) (his : i ≠ s) (hie : i ≠ e) : A i = B i := by
    apply map_eq_of_subset
    intro g hg
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hg
    have hzb : z ≠ b := fun h => hie (a.unique _ _ _ (h ▸ hz) hb)
    have hzm : z ≠ m := fun h => his (a.unique _ _ _ (h ▸ hz) hm)
    change Equiv.swap b m z ∈ B i
    rwa [Equiv.swap_apply_of_ne_of_ne hzb hzm]
  have ac (i : I) : (A i).card = (B i).card := card_map _
  have active : Active C E A := by
    refine ⟨a.three, ?_, ?_, ?_, ?_⟩
    · intro i hi g hg
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hg
      change Equiv.swap b m z ∈ C
      rw [Equiv.swap_apply_def]
      split
      · exact a.inside _ a.first.1 hm
      split
      · exact a.inside _ a.active_pair hb
      · exact a.inside _ hi hz
    · intro i hi
      rw [unchanged i (fun h => hi (h.symm ▸ a.first.1))
        (fun h => hi (h.symm ▸ a.active_pair))]
      exact a.bare _ hi
    · intro g
      obtain ⟨z, hz⟩ := τ.surjective g
      obtain ⟨i, hi⟩ := a.cover z
      exact ⟨i, mem_map.mpr ⟨z, hi, hz⟩⟩
    · intro i j g hi hj
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hi
      obtain ⟨w, hw, he⟩ := mem_map.mp hj
      exact a.unique _ _ _ hz (τ.toEmbedding.injective he ▸ hw)
  have hd : Double C s r E A :=
    ⟨active, a.distinct, ⟨a.first.1, (ac s).trans a.first.2⟩,
      ⟨a.second.1, (ac r).trans a.second.2⟩,
      fun j hj hs hr => (ac j).trans (a.pair _ hj hs hr)⟩
  exact ⟨hd, (unchanged r (Ne.symm a.distinct) (Ne.symm a.er)).trans a.persistent, unchanged⟩

theorem Opposite.bl (a : Opposite v C s P N U r E B Z e p q t d x y b l m α) : b ≠ l :=
  fun h => a.bn (h.symm ▸ mem_insert_self _ _)

theorem Opposite.bm (a : Opposite v C s P N U r E B Z e p q t d x y b l m α) : b ≠ m :=
  fun h => a.bn (h.symm ▸ mem_insert_of_mem (mem_singleton_self _))

theorem Opposite.xm (a : Opposite v C s P N U r E B Z e p q t d x y b l m α) : x ≠ m :=
  fun h => a.xL (h.symm ▸ mem_insert_of_mem (mem_singleton_self _))

variable [Fintype G]

theorem Opposite.order (a : Opposite v C s P N U r E B Z e p q t d x y b l m α)
    (n : Chosen v C W s P N) (hv : ∀ i g, 0 ≤ v i g)
    (hf : Floor v C s N) (hu : Covers v C U s U) (quiet : QuietFor v C s (some U))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (firm : Firm v C s N U B) :
    v e m ≤ v e b := by
  by_contra hn
  have hb : b ∈ B e := by rw [a.new_pair]; simp
  have hm : m ∈ B s := by rw [a.new_pool]; simp
  let A (i : I) := (B i).map (Equiv.swap b m).toEmbedding
  obtain ⟨hA, hU, stay⟩ := a.swap_stock hb hm
  have hAe : A e = {x,m} := by
    unfold A
    rw [a.new_pair, map_insert, map_singleton, Equiv.toEmbedding_apply,
      Equiv.toEmbedding_apply, Equiv.swap_apply_of_ne_of_ne a.xb a.xm,
      Equiv.swap_apply_left]
  have hl : l ∈ B s := by rw [a.new_pool]; simp
  have hJ : ({b,l} : Finset G) ⊆ A s := by
    apply insert_subset
    · exact mem_map.mpr ⟨m, hm, Equiv.swap_apply_right _ _⟩
    · exact singleton_subset_iff.mpr (mem_map.mpr
        ⟨l, hl, Equiv.swap_apply_of_ne_of_ne (Ne.symm a.bl) a.distinctLabels⟩)
  have he : value v e (B e) < value v e (A e) := by
    rw [a.new_pair, hAe, value, value, sum_pair a.xb, sum_pair a.xm]
    exact add_lt_add_right (lt_of_not_ge hn) _
  have gain : Improves v s B A := by
    refine ⟨?_, e, a.es, he⟩
    intro i his
    by_cases hie : i = e
    · subst i; exact he.le
    exact le_of_eq (congrArg (value v i) (stay i his hie).symm)
  exact firm.no_gain hA hU a.gain gain hv quiet n hf a.oldHeads hu no hJ
    (card_pair a.bl) a.dear.le

theorem Opposite.charged (a : Opposite v C s P N U r E B Z e p q t d x y b l m α)
    (n : Chosen v C W s P N) (h8 : C.card = 8) (hv : ∀ i g, 0 ≤ v i g)
    (generic : ∀ i, Function.Injective (value v i)) (hf : Floor v C s N)
    (hu : Covers v C U s U) (quiet : QuietFor v C s (some U))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (firm : Firm v C s N U B) :
    t ≠ e := by
  intro he
  obtain ⟨hqt, hq, _⟩ := a.stopped n h8 hv generic hf hu quiet no he
  have hprice := a.order n hv hf hu quiet no firm
  have hqe := hqt.trans he
  rw [← hqe] at hprice
  have hsub : ({b,l} : Finset G) ⊆ insert b {l,m} :=
    insert_subset_insert b (singleton_subset_iff.mpr (mem_insert_self _ _))
  have hcost := a.descendant n h8 hv hf (i := q) .refl hsub (card_pair a.bl)
  rw [hq] at hcost
  have hne : ({b,l} : Finset G) ≠ {l,m} := fun h => a.bn (h ▸ mem_insert_self _ _)
  have hlt := lt_of_le_of_ne hcost ((generic q).ne hne)
  rw [value, value, sum_pair a.bl, sum_pair a.distinctLabels] at hlt
  linarith

structure Charged (v : I → G → ℝ) (C : Finset G) (s : I) (P : Finset I)
    (N : I → Finset G) (U : Finset G) (r : I) (E : Finset I) (B : I → Finset G)
    (Z : Finset I) (e p q t : I) (d x y b l m : G) (α : I) :
    Prop extends Opposite v C s P N U r E B Z e p q t d x y b l m α where
  best : Firm v C s N U B
  nontrivial : t ≠ e
  no_left : ¬ Walk (edge v s N) q p
  left_floor : ∀ i, Walk (edge v s N) q i → value v i (N p) ≤ value v i (N i)
  right_floor : ∀ i, Walk (edge v s N) q i → ∀ J ⊆ insert b {l,m}, J.card = 2 →
      value v i J ≤ value v i (N i)

theorem Cross.charge (a : Cross v C s N U r E B Z e)
    (n : Chosen v C W s P N) (h8 : C.card = 8) (hv : ∀ i g, 0 ≤ v i g)
    (generic : ∀ i, Function.Injective (value v i)) (hf : Floor v C s N)
    (hu : Covers v C U s U) (quiet : QuietFor v C s (some U))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (firm : Firm v C s N U B) :
    ∃ p q t d x y b l m α, Charged v C s P N U r E B Z e p q t d x y b l m α := by
  obtain ⟨p, q, t, a'⟩ := a.frame hv hf n.toInventory generic n.clear hu no
  obtain ⟨d, x, y, b, L, arms⟩ := a'.arms n.toInventory hv hf
  obtain ⟨l, m, α, _, h⟩ := arms.opposite n h8 hv generic hf hu no
  exact ⟨p, q, t, d, x, y, b, l, m, α, h, firm,
    h.charged n h8 hv generic hf hu quiet no firm, h.no_qp n h8 hv generic hf hu quiet no,
    fun _ path => h.left_paid n h8 hv generic hf hu quiet no path,
    fun _ path _ hJ hc => h.descendant n h8 hv hf path hJ hc⟩

theorem Start.charged (n : Start v C f W s P N) (w : PaidThree v C E W)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i))
    (h8 : C.card = 8) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∃ U r E' B Z e p q t d x y b l m α,
      Charged v C s P N U r E' B Z e p q t d x y b l m α := by
  have quiet : Quiet v C s := quiet_of_rank w n.rank hv h8 no no4
  obtain ⟨i, hi, g, hg, hlt⟩ := n.wanted
  have h3 : ((N s).erase g).card = 3 := by rw [card_erase_of_mem hg, n.choice.quartet.1]
  obtain ⟨r, E', B, ready, firm⟩ := n.choice.best hv (quiet.localise none)
    (quiet.localise _) n.floor (erase_subset _ _) h3 ⟨i, hi, hlt⟩
  obtain ⟨Z, z⟩ := n.terminal_of_ready hv generic no ready
  obtain ⟨e, he, hout⟩ := n.escape z hv no
  have a : Cross v C s N ((N s).erase g) r E' B Z e := ⟨z, he, hout⟩
  exact ⟨_, _, _, _, _, _, a.charge n.choice h8 hv generic n.floor
    (a.whole hv generic n.rank.mark n.rank.top a.side.hole) (quiet.localise _) no firm⟩

#print axioms Cross.charge
#print axioms Start.charged
#print axioms Opposite.order
#print axioms Opposite.charged
end EFXNPlusFive.FreeHole
