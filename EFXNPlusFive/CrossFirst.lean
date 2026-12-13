import EFXNPlusFive.CrossTender
import EFXNPlusFive.FreeFreightMobile

/-!
# Payment for the first pure exchange

The first exterior singleton z is more valuable than the residual
triple at the entry. Otherwise awarding the triple there and omitting z
gives a real optional-pure certificate. Its old matching is the actual
pre-splice exterior, not the new w-seat whose head bill is at issue.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J L D S : Finset G} {P E Z X Y : Finset I}
  {s t r e p q i j α w : I} {N W B R A : I → Finset G} {f : I → G} {k z d x y b l m : G}
  [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]

/-- The optional trial may use a new vacancy but the triple owner
is always an old descendant of q. No global rank is assumed here. -/
def OptionalGuard (v : I → G → ℝ) (C : Finset G) (s : I) (N : I → Finset G) (q : I) : Prop :=
  ∀ {k t P A i}, Mobile v C k t P A → i ∈ P → (A i).card = 3 →
    (∀ j ∈ P, j ≠ i → (A j).card = 2) → Switch v C t i A → Walk (edge v s N) q i → False

theorem optionalGuard_of_rank (w : PaidThree v C P W)
    (rank : Rank v C f) (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    OptionalGuard v C s N q := by
  intro k t P A i m hi h3 pair _ _
  have quiet : Quiet v C t := quiet_of_rank w rank hv h8 no no4
  exact quiet.localise (some (A i)) m
    ⟨i, hi, rfl, h3, pair⟩

omit [DecidableEq I] [Fintype I] in
theorem split_partition (v : I → G → ℝ) (C U : Finset G) (X : Finset I) :
    Partition C (outerS v C U X) (X.biUnion (headS v C U)) :=
  ⟨(outerS_split v C U X).1, (outerS_split v C U X).2⟩

theorem Corridor.possible (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i))
    (mark : ∀ i, f i ∈ C) (top : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hi : i ∈ X) :
    ∃ g ∈ U, Covers v C U i (U.erase g) := by
  obtain ⟨g, hg, hgt⟩ := a.high hv generic mark top (a.chamber.sub hi)
  obtain ⟨k, hk, hmax⟩ := exists_max_image U (fun k => value v i (U.erase k)) ⟨g, hg⟩
  exact ⟨k, hk, fun y hy => (top i y hy).trans (hgt.le.trans (hmax _ hg)), hmax⟩

theorem Corridor.cross_paid (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (hv : ∀ i g, 0 ≤ v i g) (hz : z ∈ outerS v C U X) (hi : i ∈ X)
    (h : Covers v C U i D) :
    Covers v C (B s) i D ∧ v i z ≤ value v i D :=
  ⟨⟨h.1, (a.upgrade hv (a.chamber.sub hi) h).2.1⟩, (outerS_lt hz hi h).le⟩

theorem Corridor.higher (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (n : Inventory C s P N) (generic : ∀ i, Function.Injective (value v i))
    (clear : Quartet.Clear (edge v s N))
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N)
    (mark : ∀ i, f i ∈ C) (top : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hu : Covers v C U s U) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (guard : OptionalGuard v C s N q)
    (u : Splice v C E X e w B R) (hR : R w = {z}) :
    value v w (B s) < v w z := by
  by_contra hn
  have hy := le_of_not_gt hn
  have hprice := (a.first_price u n generic clear hv hf hu no).1
  have hwz : value v w (N w) < v w z := by simpa [hR, value] using hprice
  have hws : w ≠ s := fun h => a.root (h.symm ▸ a.chamber.hole)
  obtain ⟨hz, ht⟩ := a.tandem u hR
  obtain ⟨g, hg, paid⟩ := a.possible hv generic mark top a.chamber.first
  have hU : U.card = 3 := by rw [← a.persistent]; exact a.second.2
  have hQD : Disjoint (U.erase g) (B e) := disjoint_left.mpr
    (fun _ hx he => a.er (a.unique _ _ _ he (a.persistent.symm ▸ mem_of_mem_erase hx)))
  have hQJ : Disjoint (U.erase g) (B s) := disjoint_left.mpr
    (fun _ hx hs => a.distinct (a.unique _ _ _ hs (a.persistent.symm ▸ mem_of_mem_erase hx)))
  have old (i : I) (hi : i ∉ X) : Covers v C (B s) i (B i) := by
    have h := a.paid i (fun h => hi (h.symm ▸ a.chamber.hole))
    exact ⟨h.1, h.2.1⟩
  have curr (i : I) (hi : i ∉ X) :
      Covers v C (B s) i (Function.update R w (B s) i) ∧
        v i z ≤ value v i (Function.update R w (B s) i) := by
    by_cases hiw : i = w
    · subst i; rw [Function.update_self]
      exact ⟨⟨fun y hy' => (hf w hws y hy').trans (hwz.le.trans hy),
        fun _ _ => value_mono_of_nonnegative v hv _ (erase_subset _ _)⟩, hy⟩
    rw [Function.update_of_ne hiw]
    have h := old i hi
    have hle := u.more i hiw
    refine ⟨⟨fun _ h' => (h.1 _ h').trans hle, fun _ h' => (h.2 _ h').trans hle⟩, ?_⟩
    have his : i ≠ s := fun h => hi (h.symm ▸ a.chamber.hole)
    have hzN : v i z ≤ value v i (N i) := by
      simpa [hR, value] using a.sole u n generic clear hi hiw
    exact hzN.trans ((a.gain.1 _ his).trans hle)
  obtain ⟨M, A, j, mob, hj, hjM, he, hp, sw⟩ :=
    a.freight.mobile ht hv (split_partition v C U X) hz
      ⟨a.pair_size, a.inside e a.active_pair⟩
      ⟨by rw [card_erase_of_mem hg, hU],
        (erase_subset g U).trans (a.sub.trans n.quartet.2)⟩
      ⟨a.first.2, a.inside s a.first.1⟩ hQD hQJ
      a.chamber.hole (mem_erase.mpr ⟨a.ps n, a.chamber.first⟩) a.chamber.active
      (fun _ hi _ hm => a.cross_paid hv hz hi (mem_headS.mp hm).2)
      (a.cross_paid hv hz a.chamber.first paid) old curr
  exact guard mob hjM (by rw [he, a.first.2]) hp sw (a.follow _ hj)

/-- The exterior shift actually pays both first-label thresholds and
the heads of the residual triple, not merely the pre-creation floor. -/
structure Shifted (v : I → G → ℝ) (C : Finset G) (s : I) (P : Finset I)
    (N : I → Finset G) (U : Finset G) (r : I) (E : Finset I) (B : I → Finset G)
    (Z : Finset I) (e p q t : I) (d x y b l m : G) (α : I)
    (X : Finset I) (w : I) (R : I → Finset G) (z k : G) :
    Prop extends Corridor v C s P N U r E B Z e p q t d x y b l m α X w where
  patch : Splice v C E X e w B R
  tendered : Tender v X (outerS v C U X) N w k
  label : z ∈ outerS v C U X
  here : R w = {z}
  dearer : value v w (B s) < v w z
  only : Sole v X N w z
  route : Walk (advance v s N X w R) w e
  shipped : Freight X (outerS v C U X) (B e) R
  raises : value v e (N e) < value v e (B e)
  retained : ∀ i ∉ X, value v i (N i) ≤ value v i (R i)
  dues : ∀ i ∉ X, v i z ≤ value v i (R i) ∧ v i k ≤ value v i (R i)
  guarded : ∀ i ∉ X, Covers v C (B s) i (R i)

theorem Corridor.shifted (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (n : Inventory C s P N) (generic : ∀ i, Function.Injective (value v i))
    (clear : Quartet.Clear (edge v s N))
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N)
    (mark : ∀ i, f i ∈ C) (top : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hu : Covers v C U s U) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (guard : OptionalGuard v C s N q) :
    ∃ R z k, Shifted v C s P N U r E B Z e p q t d x y b l m α X w R z k := by
  obtain ⟨k, dk⟩ := a.tender n generic clear
  obtain ⟨R, u⟩ := a.splice
  obtain ⟨z, hz, he⟩ := a.chamber.exterior u.toActive u.same a.root (a.pure_at a.root a.long)
  obtain ⟨hgt, path⟩ := a.first_price u n generic clear hv hf hu no
  have hdear := a.higher n generic clear hv hf mark top hu no guard u he
  have hsole : Sole v X N w z := by
    intro i hi hiw
    simpa [he, value] using a.sole u n generic clear hi hiw
  have more (i : I) (hi : i ∉ X) : value v i (N i) ≤ value v i (R i) := by
    by_cases h : i = w
    · subst i; exact hgt.le
    exact (a.gain.1 i (fun h => hi (h.symm ▸ a.chamber.hole))).trans (u.more _ h)
  refine ⟨R, z, k, a, u, dk, hz, he, hdear, hsole, path, a.freight_of u.toActive u.same u.pair,
    ?_, more, ?_, ?_⟩
  · apply lt_of_le_of_ne (a.gain.1 e a.es)
    exact (generic e).ne (fun h => a.end_moved u n (u.pair.trans h.symm))
  · intro i hi
    by_cases h : i = w
    · subst i; simpa [he, value] using dk.least z hz hsole
    exact ⟨(hsole i hi h).trans (more _ hi), (dk.sole i hi h).trans (more _ hi)⟩
  · intro i hi
    have his : i ≠ s := fun h => hi (h.symm ▸ a.chamber.hole)
    refine ⟨fun g hg => (hf _ his g hg).trans (more i hi), ?_⟩
    intro g hg
    by_cases h : i = w
    · subst i
      have hw : value v w (B s) ≤ value v w (R w) := by simpa [he, value] using hdear.le
      exact (value_mono_of_nonnegative v hv _ (erase_subset _ _)).trans hw
    exact ((a.paid i his).2.1 g hg).trans (u.more i h)

theorem Start.shifted (n : Start v C f W s P N) (w : PaidThree v C E W)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i))
    (h8 : C.card = 8) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∃ U r E' B Z e p q t d x y b l m α X w' R z k,
      Shifted v C s P N U r E' B Z e p q t d x y b l m α X w' R z k := by
  obtain ⟨U, r, E', B, Z, e, p, q, t, d, x, y, b, l, m, α, a⟩ :=
    n.charged w hv generic h8 no no4
  have hu := a.whole hv generic n.rank.mark n.rank.top a.side.hole
  obtain ⟨X, w', c⟩ := a.corridor n.choice.toInventory n.floor hv generic n.clear hu no
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    c.shifted n.choice.toInventory generic n.clear hv n.floor n.rank.mark n.rank.top hu no
      (optionalGuard_of_rank w n.rank hv h8 no no4)⟩

#print axioms Corridor.higher
#print axioms Corridor.shifted
#print axioms Start.shifted
end EFXNPlusFive.FreeHole
