import EFXNPlusFive.CommonTopSelector
import EFXNPlusFive.Quartet

/-!
# Fixed-core joint selector on the paid-three domain [822]

The labels in C, the actual singleton receipts off C and the cardinality
of the active *positions* are kept fixed under comparisons. The owners of
these positions may change. Priority is taken only over this joint domain.
-/
namespace EFXNPlusFive.CommonJoint

open Finset Early CommonTopRepair
open EFXNPlusFive.Quartet (Clear Walk Route)

variable {I G : Type*} {v : I → G → ℝ} {C : Finset G}
  {P : Finset I} {B : I → Finset G} {rank : I → ℕ}

def Arc (v : I → G → ℝ) (B : I → Finset G) (i j : I) : Prop :=
  value v i (B i) < value v i (B j)

def Source (v : I → G → ℝ) (B : I → Finset G) (j : I) : Prop :=
  ∀ i, value v i (B j) ≤ value v i (B i)

def Bank (v : I → G → ℝ) (C : Finset G) (B : I → Finset G) : Prop :=
  ∀ i x, x ∈ C → v i x ≤ value v i (B i)

/-- Unpriced physical slots. This permits changing the packets first,
then assigning the resulting slots along a permutation. -/
structure Deck (C : Finset G) (P : Finset I) (B : I → Finset G) : Prop where
  three : P.card = 3
  multiple : ∀ i ∈ P, 2 ≤ (B i).card ∧ B i ⊆ C
  bare : ∀ i ∉ P, ∃ q, q ∉ C ∧ B i = {q}
  outside : ∀ q ∉ C, ∃ i, q ∈ B i
  unique : ∀ i j q, q ∈ B i → q ∈ B j → i = j

theorem deck (p : PaidThree v C P B) : Deck C P B :=
  ⟨p.three,p.active,p.bare,p.outside,p.unique⟩

theorem Deck.assigned (k : Deck C P B) (i : I) : (B i).Nonempty := by
  by_cases hi : i ∈ P
  · exact card_pos.mp (lt_of_lt_of_le (by decide) (k.multiple i hi).1)
  obtain ⟨q,_,he⟩ := k.bare i hi
  rw [he]
  exact singleton_nonempty _

theorem Deck.where_active (k : Deck C P B) (i : I) {x : G} (hx : x ∈ B i) :
    x ∈ C ↔ i ∈ P := by
  refine ⟨fun hc => ?_,fun hi => (k.multiple i hi).2 hx⟩
  by_contra hi
  obtain ⟨q,hq,he⟩ := k.bare i hi
  rw [he,mem_singleton] at hx
  exact hq (hx ▸ hc)

theorem Deck.permute (k : Deck C P B) (σ : Equiv.Perm I) :
    Deck C (P.map σ.symm.toEmbedding) (fun i => B (σ i)) := by
  have hm (i : I) : i ∈ P.map σ.symm.toEmbedding ↔ σ i ∈ P := by
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      simpa using hj
    · exact fun hi => mem_map.mpr ⟨σ i,hi,σ.symm_apply_apply i⟩
  refine ⟨by rw [card_map,k.three], fun i hi => k.multiple _ ((hm i).mp hi),
    fun i hi => k.bare _ (fun h => hi ((hm i).mpr h)),?_,?_⟩
  · intro q hq
    obtain ⟨j,hj⟩ := k.outside q hq
    exact ⟨σ.symm j,by simpa using hj⟩
  · exact fun i j q hi hj => σ.injective (k.unique _ _ _ hi hj)

/-- Strict whole envy is the only graph used here. -/
theorem source_iff (j : I) : Source v B j ↔ ∀ i, ¬ Arc v B i j :=
  ⟨fun h i => not_lt_of_ge (h i),fun h i => le_of_not_gt (h i)⟩

theorem Source.no_entry {j i : I} (s : Source v B j) (path : Walk (Arc v B) i j) :
    i = j := by
  cases path with
  | refl => rfl
  | tail _ edge => exact (not_lt_of_ge (s _) edge).elim

variable [DecidableEq I] [deG : DecidableEq G]

/-- Replace one slot. This does not choose its eventual holder. -/
def swapIn (B : I → Finset G) (s : I) (T : Finset G) (i : I) :=
  if i = s then T else B i

omit [DecidableEq G] in
@[simp] theorem swapIn_self (B : I → Finset G) (s : I) (T : Finset G) :
    swapIn B s T s = T := ite_eq_left rfl

omit [DecidableEq G] in
theorem swapIn_off {s i : I} (T : Finset G) (hne : i ≠ s) : swapIn B s T i = B i :=
  ite_eq_right hne

omit [DecidableEq G] in
theorem Deck.change (k : Deck C P B) {s : I} (hs : s ∈ P)
    {T : Finset G} (ht : T ⊆ C) (hc : 2 ≤ T.card)
    (dis : ∀ j, j ≠ s → Disjoint T (B j)) : Deck C P (swapIn B s T) := by
  refine ⟨k.three,?_,?_,?_,?_⟩
  · intro i hi
    by_cases h : i = s
    · rw [h,swapIn_self]
      exact ⟨hc,ht⟩
    rw [swapIn_off _ h]
    exact k.multiple i hi
  · intro i hi
    rw [swapIn_off _ (fun e : i = s => hi (e.symm ▸ hs))]
    exact k.bare i hi
  · intro q hq
    obtain ⟨i,hi⟩ := k.outside q hq
    have h : i ≠ s := fun e => hq ((k.multiple _ hs).2 (e ▸ hi))
    exact ⟨i,by rwa [swapIn_off _ h]⟩
  · intro i j x hi hj
    by_cases h : i = s <;> by_cases h' : j = s
    · exact h.trans h'.symm
    · rw [h,swapIn_self] at hi
      rw [swapIn_off _ h'] at hj
      exact (disjoint_left.mp (dis j h') hi hj).elim
    · rw [h',swapIn_self] at hj
      rw [swapIn_off _ h] at hi
      exact (disjoint_left.mp (dis i h) hj hi).elim
    rw [swapIn_off _ h] at hi
    rw [swapIn_off _ h'] at hj
    exact k.unique i j x hi hj

omit [DecidableEq I] in
theorem Deck.local_disjoint (k : Deck C P B) {s : I} {x : G}
    (xf : ∀ i, x ∉ B i) {T : Finset G} (ht : T ⊆ insert x (B s)) :
    ∀ j, j ≠ s → Disjoint T (B j) := by
  intro j hj
  apply disjoint_left.mpr
  intro z hz hjz
  rcases mem_insert.mp (ht hz) with rfl|h
  · exact xf j hjz
  exact hj (k.unique _ _ _ hjz h)

omit [DecidableEq I] in
theorem Deck.two_disjoint (k : Deck C P B) {s u : I} (hsu : s ≠ u) {x y : G}
    (xy : x ≠ y) (xf : ∀ i, x ∉ B i) (yf : ∀ i, y ∉ B i)
    {T W : Finset G} (ht : T ⊆ insert x (B s)) (hw : W ⊆ insert y (B u)) :
    Disjoint T W := by
  apply disjoint_left.mpr
  intro z hz hz'
  rcases mem_insert.mp (ht hz) with h|h <;> rcases mem_insert.mp (hw hz') with l|l
  · exact xy (h.symm.trans l)
  · exact xf u (h ▸ l)
  · exact yf s (l ▸ h)
  exact hsu (k.unique _ _ _ h l)

omit [DecidableEq I] in
theorem Deck.paid (k : Deck C P B) (pay : Bank v C B) (efx : LiteralEFX v B) :
    PaidThree v C P B := by
  refine ⟨k.three,k.multiple,k.bare,k.outside,k.unique,pay,?_⟩
  intro d
  cases Subsingleton.elim d deG
  exact efx

omit [DecidableEq I] in
theorem pair_guard {T : Finset G} (hs : T ⊆ C) (hc : T.card = 2) (pay : Bank v C B) :
    Guarded v B T := by
  intro i z hz
  have h1 : (T.erase z).card = 1 := by rw [card_erase_of_mem hz,hc]
  obtain ⟨x,hx⟩ := card_eq_one.mp h1
  have hm : x ∈ T := mem_of_mem_erase (by rw [hx]; simp)
  rw [hx]
  simpa only [value,sum_singleton] using pay i x (hs hm)

omit [DecidableEq I] in
theorem Deck.admissible (k : Deck C P B) (efx : LiteralEFX v B) : Admissible v B :=
  ⟨k.assigned,k.unique,efx⟩

variable [Fintype I] [Fintype G]

/-- The actual lexicographic domain. Incumbent labels have no privileged
owners; every paid 222/322 with this same C is a possible comparison. -/
structure Selected (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (P : Finset I) (B : I → Finset G) : Prop where
  paid : PaidThree v C P B
  best : PriorityMax rank (fun Q i => value v i (Q i)) (Joint v C) B

omit [DecidableEq I] [DecidableEq G] in
theorem select (rank : I → ℕ) (hr : Function.Injective rank) (start : ∃ Q, Joint v C Q) :
    ∃ P B, Selected v C rank P B := by
  classical
  obtain ⟨Q,⟨A,hq⟩,opt⟩ := exists_priorityMax rank hr (fun Q i => value v i (Q i))
    (Joint v C) start
  exact ⟨A,Q,hq,opt⟩

namespace Selected
variable (s : Selected v C rank P B)
include s

omit [Fintype I] [Fintype G] [DecidableEq G] [DecidableEq I] in
theorem forbid {Q : I → Finset G} (hq : Joint v C Q)
    (gain : ∀ i, value v i (B i) ≤ value v i (Q i))
    (strict : ∃ i, value v i (B i) < value v i (Q i)) : False := by
  obtain ⟨i,hi⟩ := strict
  obtain ⟨j,_,hj⟩ := s.best Q hq i hi
  exact not_lt_of_ge (gain j) hj

omit [Fintype I] [Fintype G] [DecidableEq G] [DecidableEq I] in
theorem forbid_last {Q : I → Finset G} (hq : Joint v C Q)
    {d : I} (last : ∀ i, rank i ≤ rank d)
    (gain : ∀ i, i ≠ d → value v i (B i) ≤ value v i (Q i))
    (strict : ∃ i, i ≠ d ∧ value v i (B i) < value v i (Q i)) : False := by
  obtain ⟨i,_,hi⟩ := strict
  obtain ⟨j,hj,hloss⟩ := s.best Q hq i hi
  have jne : j ≠ d := by
    rintro rfl
    exact (not_lt_of_ge (last i)) hj
  exact not_lt_of_ge (gain j jne) hloss

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem comparison (Q : I → Finset G) (k : Deck C P Q)
    (guard : ∀ j, Guarded v B (Q j)) (σ : Equiv.Perm I)
    (gain : ∀ i, value v i (B i) ≤ value v i (Q (σ i))) :
    Joint v C (fun i => Q (σ i)) := by
  refine ⟨_,(k.permute σ).paid (fun i x hx => (s.paid.paid i x hx).trans (gain i)) ?_⟩
  exact fun i j z hz => (guard _ i z hz).trans (gain i)

omit [Fintype G] [DecidableEq I] in
theorem clear : Clear (Arc v B) := by
  apply Quartet.clear_of_no_rotation
  intro σ hσ hw
  have gain (i : I) : value v i (B i) ≤ value v i (B (σ i)) := by
    rcases hσ i with he|he
    · rw [he]
    exact le_of_lt he
  exact s.forbid (s.comparison B (deck s.paid) (fun j i => s.paid.efx i j) σ gain)
    gain hw

omit [Fintype G] [DecidableEq I] in
theorem origin (i : I) :
    ∃ j, Source v B j ∧ Walk (Arc v B) j i := by
  obtain ⟨j,hj,p⟩ := Quartet.source_path s.clear i
  exact ⟨j,(source_iff j).mpr hj,p⟩


omit [Fintype G] in
/-- A guarded replacement is never strictly demanded in the cone of the
slot it discharges. Other occupied packets move intact. -/
theorem no_return {r k : I} (hr : r ∈ P) {T : Finset G}
    (ht : T ⊆ C) (hc : 2 ≤ T.card) (dis : ∀ j, j ≠ r → Disjoint T (B j))
    (guard : Guarded v B T) (path : Walk (Arc v B) r k) :
    value v k T ≤ value v k (B k) := by
  apply le_of_not_gt
  intro hw
  obtain ⟨σ,hσ⟩ := Quartet.route s.clear path
  let Q := swapIn B r T
  have hq : Deck C P Q := (deck s.paid).change hr ht hc dis
  have paid (j : I) : Guarded v B (Q j) := by
    by_cases hj : j = r
    · simpa [Q,hj] using guard
    rw [show Q j = B j from swapIn_off T hj]
    exact fun i => s.paid.efx i j
  have gain (i : I) : value v i (B i) ≤ value v i (Q (σ i)) := by
    by_cases hi : i = k
    · rw [hi,hσ.endslot]
      simpa [Q] using hw.le
    have hr' : σ i ≠ r := fun e => hi (σ.injective (e.trans hσ.endslot.symm))
    rw [show Q (σ i) = B (σ i) from swapIn_off T hr']
    rcases hσ.loose i hi with he|he
    · rw [he]
    exact le_of_lt he
  apply s.forbid (s.comparison Q hq paid σ gain) gain
  exact ⟨k, by simpa [Q,hσ.endslot] using hw⟩

omit [Fintype G] in
theorem no_local {r k : I} (hr : r ∈ P) {x : G} (hx : x ∈ C)
    (xf : ∀ i, x ∉ B i) {T : Finset G} (ht : T ⊆ insert x (B r))
    (hc : 2 ≤ T.card) (guard : Guarded v B T) (path : Walk (Arc v B) r k) :
    value v k T ≤ value v k (B k) :=
  s.no_return hr (ht.trans (insert_subset hx (s.paid.active r hr).2)) hc
    ((deck s.paid).local_disjoint xf ht) guard path

omit [Fintype G] in
/-- Two opposite-colour requests cannot run in opposite directions.
The path permutation is followed by a transposition of the two *slots*,
so that the physical replacements each start in their donor's position. -/
theorem no_cross {r u i j : I} (hr : r ∈ P) (hu : u ∈ P) (ru : r ≠ u)
    {x y : G} (hx : x ∈ C) (hy : y ∈ C) (xy : x ≠ y)
    (xf : ∀ l, x ∉ B l) (yf : ∀ l, y ∉ B l)
    {T W : Finset G} (ht : T ⊆ insert x (B r)) (hw : W ⊆ insert y (B u))
    (tc : 2 ≤ T.card) (wc : 2 ≤ W.card)
    (tg : Guarded v B T) (wg : Guarded v B W)
    (ri : Walk (Arc v B) r i) (uj : Walk (Arc v B) u j)
    (wi : value v i (B i) < value v i W)
    (tj : value v j (B j) < value v j T) : False := by
  have sep : ¬ Walk (Arc v B) u i := fun p => not_lt_of_ge (s.no_local hu hy yf hw wc wg p) wi
  obtain ⟨σ,hri,huj,hpath⟩ := Quartet.join_routes s.clear ri uj sep
  have kt := (deck s.paid).change hr (ht.trans (insert_subset hx (s.paid.active _ hr).2))
    tc ((deck s.paid).local_disjoint xf ht)
  let Q := swapIn (swapIn B r T) u W
  have kq : Deck C P Q := by
    apply kt.change hu (hw.trans (insert_subset hy (s.paid.active _ hu).2)) wc
    intro l hl
    by_cases h : l = r
    · rw [h,swapIn_self]
      exact ((deck s.paid).two_disjoint ru xy xf yf ht hw).symm
    rw [swapIn_off T h]
    exact (deck s.paid).local_disjoint yf hw l hl
  have qr : Q r = T := by simp [Q,swapIn,ru]
  have qu : Q u = W := swapIn_self _ _ _
  have qo (l : I) (h1 : l ≠ r) (h2 : l ≠ u) : Q l = B l := by simp [Q,swapIn,h1,h2]
  have guard (l : I) : Guarded v B (Q l) := by
    by_cases h1 : l = r
    · rwa [h1,qr]
    by_cases h2 : l = u
    · rwa [h2,qu]
    rw [qo l h1 h2]
    exact fun p => s.paid.efx p l
  let τ := σ.trans (Equiv.swap r u)
  have τi : τ i = u := by simp [τ,hri]
  have τj : τ j = r := by simp [τ,huj]
  have gain (l : I) : value v l (B l) ≤ value v l (Q (τ l)) := by
    by_cases li : l = i
    · rw [li,τi,qu]
      exact wi.le
    by_cases lj : l = j
    · rw [lj,τj,qr]
      exact tj.le
    have lr : σ l ≠ r := fun e => li (σ.injective (e.trans hri.symm))
    have lu : σ l ≠ u := fun e => lj (σ.injective (e.trans huj.symm))
    have htau : τ l = σ l := Equiv.swap_apply_of_ne_of_ne lr lu
    rw [htau,qo _ lr lu]
    rcases hpath l li lj with he|he
    · rw [he]
    exact le_of_lt he
  exact s.forbid (s.comparison Q kq guard τ gain) gain ⟨i,by rwa [τi,qu]⟩

omit [Fintype I] [Fintype G] in
/-- At positive offer price, every safe append would improve the joint
selector even if it changed the shape from 222 to 322. -/
theorem no_append {r : I} (hr : r ∈ P) {x : G} (hx : x ∈ C)
    (xf : ∀ i, x ∉ B i) (xp : 0 < v r x) (nn : ∀ i z, 0 ≤ v i z) :
    ¬ Guarded v B (insert x (B r)) := by
  intro hg
  let Q := swapIn B r (insert x (B r))
  have kq : Deck C P Q :=
    (deck s.paid).change hr (insert_subset hx (s.paid.active r hr).2)
      ((s.paid.active r hr).1.trans (card_le_card (subset_insert x (B r))))
      ((deck s.paid).local_disjoint xf (Subset.refl _))
  have guard (j : I) : Guarded v B (Q j) := by
    by_cases hj : j = r
    · simpa [Q,hj] using hg
    rw [show Q j = B j from swapIn_off _ hj]
    exact fun i => s.paid.efx i j
  have gain (i : I) : value v i (B i) ≤ value v i (Q i) := by
    by_cases hi : i = r
    · rw [hi]
      simpa only [Q,swapIn_self] using value_mono_of_nonnegative v nn r
        (subset_insert x (B r))
    rw [show Q i = B i from swapIn_off _ hi]
  have hw : value v r (B r) < value v r (Q r) := by
    simp only [Q,swapIn_self,value,sum_insert (xf r)]
    exact lt_add_of_pos_left _ xp
  exact s.forbid (s.comparison Q kq guard (Equiv.refl I) gain) gain ⟨r,hw⟩

end Selected

/-- A physically rooted failed offer. It may be a pair or a triple. -/
structure Request (v : I → G → ℝ) (B : I → Finset G)
    (r : I) (x : G) (T : Finset G) (i : I) : Prop where
  localSub : T ⊆ insert x (B r)
  new : x ∈ T
  size : 2 ≤ T.card
  bound : T.card ≤ (B r).card
  protectedHeads : Guarded v B T
  wants : value v i (B i) < value v i T

omit [Fintype I] [Fintype G] [DecidableEq I] in
/-- The minimal demanded subset is taken in an actual failed head. -/
theorem request_of_failure (p : PaidThree v C P B) (nn : ∀ i g, 0 ≤ v i g)
    {r : I} (hr : r ∈ P) (src : Source v B r)
    {x : G} (hx : x ∈ C) (xf : ∀ j, x ∉ B j) (bad : ¬ Guarded v B (insert x (B r))) :
    ∃ T i, Request v B r x T i := by
  unfold Guarded at bad
  push Not at bad
  obtain ⟨i,z,hz,hi⟩ := bad
  obtain ⟨T,ht,ne,⟨j,hj⟩,guard⟩ :=
    minimal_ticket nn ((insert x (B r)).erase z) ⟨i,hi⟩
  have hs := ht.trans (erase_subset z (insert x (B r)))
  have hm : x ∈ T := by
    by_contra hh
    have ht' : T ⊆ B r := fun a ha => (mem_insert.mp (hs ha)).resolve_left
      (fun e => hh (e ▸ ha))
    exact not_lt_of_ge ((value_mono_of_nonnegative v nn j ht').trans (src j)) hj
  have h2 : 2 ≤ T.card := by
    by_contra! hh
    have h1 : T.card = 1 := by have := card_pos.mpr ne; omega
    obtain ⟨a,ha⟩ := card_eq_one.mp h1
    have hac := (hs.trans (insert_subset hx (p.active r hr).2))
      (show a ∈ T by rw [ha]; simp)
    rw [ha] at hj
    exact not_lt_of_ge (p.paid j a hac) (by simpa [value] using hj)
  have hu := card_le_card ht
  rw [card_erase_of_mem hz,card_insert_of_notMem (xf r)] at hu
  exact ⟨T,j,hs,hm,h2,by omega,guard,hj⟩

/-- Data available at any unfinished [822] maximum with positive active
prices. No generic tie-breaking is needed in the ordinary returns. -/
structure Trial (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (P : Finset I) (B : I → Finset G) : Prop extends Selected v C rank P B where
  nn : ∀ i g, 0 ≤ v i g
  pos : ∀ i g, g ∈ C → 0 < v i g
  hex : Fintype.card G = Fintype.card I + 5
  no : ¬ ∃ a : OwnerMap I G, IsEFX v a
  no4 : ¬ ∃ C' P' B', PaidFour v C' P' B'

namespace Trial
variable (s : Trial v C rank P B)
include s

omit [DecidableEq I] in
theorem active_eq : active B = P := by
  ext i
  rw [mem_active]
  refine ⟨fun hi => ?_,fun h => (s.paid.active _ h).1⟩
  by_contra h
  obtain ⟨q,_,he⟩ := s.paid.bare i h
  rw [he,card_singleton] at hi
  omega

omit [DecidableEq I] in
theorem admissible : Admissible v B := (deck s.paid).admissible s.paid.efx

omit [DecidableEq I] in
theorem nonempty_free : (free B).Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  exact fun e => s.no (complete_of_free_empty s.admissible e)

omit [DecidableEq I] in
theorem free_in_core : free B ⊆ C := by
  intro x hx
  by_contra h
  obtain ⟨i,hi⟩ := s.paid.outside x h
  exact mem_free.mp hx i hi

omit [DecidableEq I] in
theorem sizes :
    ((free B).card = 1 ∧ ∃ t ∈ P, (B t).card = 3 ∧ ∀ j ∈ P, j ≠ t → (B j).card = 2) ∨
    ((free B).card = 2 ∧ ∀ j ∈ P, (B j).card = 2) := by
  have hc : (active B).card = 3 := by rw [s.active_eq,s.paid.three]
  have npos := card_pos.mpr s.nonempty_free
  have count := s.admissible.excess_count s.hex
  by_cases h : (free B).card = 1
  · rcases s.admissible.one_free_shapes s.hex h hc.ge with ⟨_,t,ht,tc,rest⟩|⟨bad,_⟩
    · rw [s.active_eq] at ht rest
      exact Or.inl ⟨h,t,ht,tc,rest⟩
    omega
  have hh : (free B).card = 2 := by omega
  have hm := s.admissible.tight_pairs s.hex (by omega)
  rw [s.active_eq] at hm
  exact Or.inr ⟨hh,hm⟩

theorem source_active {r : I} (src : Source v B r) : r ∈ P := by
  by_contra hr
  obtain ⟨x,hx⟩ := s.nonempty_free
  have hc := s.free_in_core hx
  have xf := mem_free.mp hx
  rcases s.sizes with ⟨hu,_⟩|⟨_,pairs⟩
  · apply s.no
    apply s.paid.bare_exit_of_one_spare s.nn hc xf _ hr src
    intro z hz
    by_contra miss
    have hm : z ∈ free B := mem_free.mpr (fun j hj => miss ⟨j,hj⟩)
    obtain ⟨y,he⟩ := card_eq_one.mp hu
    rw [he,mem_singleton] at hm hx
    exact hz (hm.trans hx.symm)
  obtain ⟨q,_,A,hA⟩ := s.paid.bare_exit_of_three_pairs s.nn pairs hc xf hr src
  exact s.no4 ⟨_,_,_,hA⟩

theorem get_request {r : I} (src : Source v B r) {x : G} (hx : x ∈ free B) :
    ∃ T i, Request v B r x T i :=
  request_of_failure s.paid s.nn (s.source_active src) src (s.free_in_core hx)
    (mem_free.mp hx) (s.no_append (s.source_active src) (s.free_in_core hx)
      (mem_free.mp hx) (s.pos _ _ (s.free_in_core hx)) s.nn)

theorem distinct_source {r : I} (src : Source v B r) :
    ∃ u ∈ P, Source v B u ∧ u ≠ r := by
  obtain ⟨x,hx⟩ := s.nonempty_free
  obtain ⟨T,i,q⟩ := s.get_request src hx
  obtain ⟨u,us,path⟩ := s.origin i
  refine ⟨u,s.source_active us,us,?_⟩
  intro e
  subst u
  exact not_lt_of_ge (s.no_local (s.source_active src) (s.free_in_core hx)
    (mem_free.mp hx) q.localSub q.size q.protectedHeads path) q.wants

end Trial
#print axioms Selected.no_cross
#print axioms Trial.distinct_source
end EFXNPlusFive.CommonJoint

