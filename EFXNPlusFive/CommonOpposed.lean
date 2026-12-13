import EFXNPlusFive.CommonDebt
import EFXNPlusFive.CommonLayout

/-!
# Opposed requests at two sources [903]

Treat the two possible choices of the last row with the *same* physical
menu. Its two members jointly contain the top, and all remaining packets
are pairs or bare. Thus taking the dearer member really does pay all of
the last row's prices. If the last row discharges its own packet, use a
temporary comparison and a fresh offer of the discarded atom.
-/
namespace EFXNPlusFive.CommonJoint
open Finset Early CommonTopRepair
open EFXNPlusFive.Quartet (Walk)

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P : Finset I} {B : I → Finset G}
  {rank : I → ℕ} {h g : G} {i j d : I} {Z : Finset G}

structure Opposed (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (P : Finset I) (B : I → Finset G) (h g : G) (i j : I) (Z : Finset G) : Prop where
  state : Trial v C rank P B
  top : Highest v C h
  pad : g ∈ free B
  active : i ∈ P
  other : j ∈ P
  ne : i ≠ j
  only : ∀ l, Source v B l → l = i ∨ l = j
  rest : ∀ l ∈ P, l ≠ i → l ≠ j → (B l).card = 2
  sub : Z ⊆ insert g (B i)
  size : 2 ≤ Z.card
  guarded : Guarded v B Z
  high : h ∈ Z ∨ h ∈ B j
  spare : ∃ z ∈ B i, z ∉ Z
  buyer : ∃ w, Walk (Arc v B) j w ∧ value v w (B w) < value v w Z

namespace Opposed
variable (o : Opposed v C rank P B h g i j Z)
include o

omit [DecidableEq I] in
theorem shut {w : I} (path : Walk (Arc v B) i w) : value v w Z ≤ value v w (B w) := by
  classical
  exact o.state.no_local o.active (o.state.free_in_core o.pad) (mem_free.mp o.pad)
    o.sub o.size o.guarded path

theorem slots : Deck C P (swapIn B i Z) :=
  (deck o.state.paid).change o.active
    (o.sub.trans (insert_subset (o.state.free_in_core o.pad) (o.state.paid.active _ o.active).2))
    o.size ((deck o.state.paid).local_disjoint (mem_free.mp o.pad) o.sub)

omit [DecidableEq I] in
theorem floor {w : ℝ} (first : value v d Z ≤ w) (second : value v d (B j) ≤ w)
    (z : G) (hz : z ∈ C) : v d z ≤ w := by
  apply (o.top.best d z hz).trans
  rcases o.high with hh|hh
  · exact (atom_le o.state.nn _ hh).trans first
  exact (atom_le o.state.nn _ hh).trans second

theorem heads {w : ℝ} (first : value v d Z ≤ w) (second : value v d (B j) ≤ w)
    (l : I) : Heads v d (swapIn B i Z l) w := by
  by_cases li : l = i
  · rw [li,swapIn_self]
    exact CommonTopMenu.heads_of_ge o.state.nn first
  rw [swapIn_off Z li]
  by_cases lj : l = j
  · rw [lj]
    exact CommonTopMenu.heads_of_ge o.state.nn second
  have cap := o.floor first second
  by_cases hl : l ∈ P
  · obtain ⟨x,y,_,he⟩ := card_eq_two.mp (o.rest l hl li lj)
    have sub := (o.state.paid.active _ hl).2
    rw [he] at sub ⊢
    exact pair_heads o.state.nn (cap x (sub (by simp))) (cap y (sub (by simp)))
  obtain ⟨x,_,he⟩ := o.state.paid.bare _ hl
  rw [he]
  exact bare_heads ((o.state.nn d h).trans (cap _ o.top.label))

/-- No whole-receipt gain at the last row is assumed. The comparison
is checked on both menu prices at that row and the old guards elsewhere. -/
theorem repriced (σ : I → I) {A : Finset I}
    (k : Deck C A (fun l => swapIn B i Z (σ l)))
    (first : value v d Z ≤ value v d (swapIn B i Z (σ d)))
    (second : value v d (B j) ≤ value v d (swapIn B i Z (σ d)))
    (gain : ∀ l, l ≠ d → value v l (B l) ≤ value v l (swapIn B i Z (σ l))) :
    PaidThree v C A (fun l => swapIn B i Z (σ l)) := by
  apply k.paid
  · intro l z hz
    by_cases ld : l = d
    · subst l
      exact o.floor first second z hz
    exact (o.state.paid.paid l z hz).trans (gain l ld)
  intro l r z hz
  by_cases ld : l = d
  · subst l
    exact o.heads first second (σ r) z hz
  apply le_trans _ (gain l ld)
  dsimp only at hz ⊢
  by_cases ri : σ r = i
  · rw [ri,swapIn_self] at hz ⊢
    exact o.guarded l z hz
  rw [swapIn_off Z ri] at hz ⊢
  exact o.state.paid.efx l (σ r) z hz

/-- At the last row, prefer the *other* source packet. Its old source
may be the terminal of the opposite path. Only the two terminal slots
are transposed. -/
theorem other_forbidden (last : ∀ l, rank l ≤ rank d)
    (path : Walk (Arc v B) i d) (choice : value v d Z ≤ value v d (B j)) : False := by
  obtain ⟨w,jw,want⟩ := o.buyer
  have sep : ¬ Walk (Arc v B) i w := fun p => not_lt_of_ge (o.shut p) want
  have wd : w ≠ d := fun e => sep (e.symm ▸ path)
  obtain ⟨σ,hjw,hid,hpath⟩ := Quartet.join_routes o.state.clear jw path sep
  let τ := σ.trans (Equiv.swap i j)
  have τw : τ w = i := by simp [τ,hjw]
  have τd : τ d = j := by simp [τ,hid]
  have endw : swapIn B i Z (τ w) = Z := by rw [τw,swapIn_self]
  have endd : swapIn B i Z (τ d) = B j := by rw [τd,swapIn_off Z o.ne.symm]
  have gain (l : I) (ld : l ≠ d) : value v l (B l) ≤ value v l (swapIn B i Z (τ l)) := by
    by_cases lw : l = w
    · rw [lw,endw]
      exact want.le
    have li : σ l ≠ i := fun e => ld (σ.injective (e.trans hid.symm))
    have lj : σ l ≠ j := fun e => lw (σ.injective (e.trans hjw.symm))
    have htau : τ l = σ l := Equiv.swap_apply_of_ne_of_ne li lj
    rw [htau,swapIn_off Z li]
    rcases hpath l lw ld with he|he
    · rw [he]
    exact le_of_lt he
  have new := o.repriced (d:=d) τ (o.slots.permute τ)
    (by rw [endd]; exact choice) (by rw [endd]) gain
  exact o.state.forbid_last ⟨_,new⟩ last gain ⟨w,wd,by rwa [endw]⟩

/-- The last row wants the replacement and is different from its
discharged owner. The first vertex on the shifted path gains strictly. -/
theorem first_forbidden (last : ∀ l, rank l ≤ rank d)
    (path : Walk (Arc v B) i d) (id' : i ≠ d)
    (choice : value v d (B j) ≤ value v d Z) : False := by
  obtain ⟨σ,hσ⟩ := Quartet.route o.state.clear path
  have endd : swapIn B i Z (σ d) = Z := by rw [hσ.endslot,swapIn_self]
  have off (l : I) (ld : l ≠ d) : σ l ≠ i :=
    fun e => ld (σ.injective (e.trans hσ.endslot.symm))
  have gain (l : I) (ld : l ≠ d) : value v l (B l) ≤ value v l (swapIn B i Z (σ l)) := by
    rw [swapIn_off Z (off l ld)]
    rcases hσ.loose l ld with he|he
    · rw [he]
    exact le_of_lt he
  have new := o.repriced (d:=d) σ (o.slots.permute σ)
    (by rw [endd]) (by rw [endd]; exact choice) gain
  apply o.state.forbid_last ⟨_,new⟩ last gain
  refine ⟨i,id',?_⟩
  rw [swapIn_off Z (off i id')]
  exact (hσ.loose i id').resolve_left (off i id')

/-- The last row itself gives up the old packet and takes the replacement.
The old receipt dominates the replacement at this one changed owner.
Consequently every temporary source away from that owner was already
an old source. The owner itself is envied by the strict buyer. -/
theorem own_forbidden (last : ∀ l, rank l ≤ rank i)
    (choice : value v i (B j) ≤ value v i Z) : False := by
  let Q := swapIn B i Z
  have qi : Q i = Z := swapIn_self _ _ _
  have same (l : I) (li : l ≠ i) : Q l = B l := swapIn_off _ li
  have gain (l : I) (li : l ≠ i) : value v l (B l) ≤ value v l (Q l) := by rw [same l li]
  have new : PaidThree v C P Q := o.repriced (d:=i) (fun l => l) o.slots
    (by rw [swapIn_self]) (by rw [swapIn_self]; exact choice) gain
  have debt := o.state.debt last new gain
  obtain ⟨w,_,want⟩ := o.buyer
  have down : value v i Z ≤ value v i (B i) := o.shut .refl
  have wi : w ≠ i := by
    rintro rfl
    exact not_lt_of_ge down want
  have only (r : I) (src : Source v Q r) : r = j := by
    have ri : r ≠ i := by
      intro e
      have h := src w
      rw [e,qi,same w wi] at h
      exact not_lt_of_ge h want
    apply (o.only r ?_).resolve_left ri
    intro l
    have h := src l
    rw [same r ri] at h
    by_cases li : l = i
    · rw [li,qi] at h
      exact li.symm ▸ h.trans down
    rwa [same l li] at h
  obtain ⟨z,hz,out⟩ := o.spare
  have zc := (o.state.paid.active _ o.active).2 hz
  have fresh (l : I) : z ∉ Q l := by
    by_cases li : l = i
    · rwa [li,qi]
    rw [same l li]
    exact fun he => li (o.state.paid.unique l i z he hz)
  exact debt.single_source_impossible o.state.nn o.other o.ne.symm only zc fresh
    (o.state.pos _ _ zc)

theorem forbidden (last : ∀ l, rank l ≤ rank d) (path : Walk (Arc v B) i d) : False := by
  rcases le_total (value v d Z) (value v d (B j)) with choice|choice
  · exact o.other_forbidden last path choice
  by_cases id' : i = d
  · subst d
    exact o.own_forbidden last choice
  exact o.first_forbidden last path id' choice

end Opposed
#print axioms Opposed.forbidden
end EFXNPlusFive.CommonJoint
