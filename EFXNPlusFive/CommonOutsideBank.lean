import EFXNPlusFive.CommonPadMenu

/-!
# Every winning outside assignment pays h+g [1462]

Separate the origin of a strict objection into the actual mixed slot
and an actual pure slot. The same pad-transfer lemma handles both. The
other mixed pair is bought on the winning assignment; the assigned
mixed pair need not be guarded unless it is a source.
-/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk)

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {B : I → Finset G}
  {rank : I → ℕ} {h u g c e x y z : G} {p t m i j r : I} {σ : Equiv.Perm I}

def SideSource (v : I → G → ℝ) (B : I → Finset G) (t m : I)
    (Q : I → Finset G) (r : I) : Prop :=
  ∀ i, Side v B t m i → value v i (Q r) ≤ value v i (Q i)

namespace Remount
variable (s : Remount v C rank B p t m h u g c e σ)
include s

theorem mixed_old (ha : x ∈ B p) (hi : ¬ Side v B t m i) :
    value v i {x,u} ≤ value v i (B i) :=
  le_of_not_gt fun b => hi (s.mixed_side ha b)

theorem pure_guard (hr : Side v B t m r) (rp : σ r ≠ p)
    (src : SideSource v B t m (hold B p c u σ) r) (i : I) :
    value v i (hold B p c u σ r) ≤ value v i (hold B p c u σ i) := by
  by_cases hi : Side v B t m i
  · exact src i hi
  rw [hold,seated_off rp]
  exact (Outside.closed_price hi (s.chosen.stays r hr)).trans (s.chosen.gain i)

theorem pure_pad (hr : Side v B t m r) (rp : σ r ≠ p)
    (src : SideSource v B t m (hold B p c u σ) r)
    (orient : (z = e ∧ y = g) ∨ (z = g ∧ y = e)) :
    Pad v C rank B p t m h u g c e σ r z y := by
  refine ⟨s,hr,orient,?_⟩
  intro i _
  obtain ⟨a,_,he⟩ := s.pure_slot hr rp
  have zc : z ∈ C := orient.elim
    (fun h' => h'.1.symm ▸ s.active s.other) (fun h' => h'.1.symm ▸ s.spare.mem)
  have guard := s.pure_guard hr rp src i
  unfold hold at guard ⊢
  rw [he] at guard ⊢
  exact pair_heads s.trial.nn ((s.paid.paid i z zc).trans (s.chosen.gain i))
    (by simpa only [value,sum_singleton] using guard)

/-- The price of the physical X source strictly exceeds all three
original menu prices at m. This includes the private first receipt. -/
theorem pure_pressure (hr : Side v B t m r) (rp : σ r ≠ p)
    (src : SideSource v B t m (hold B p c u σ) r) :
    value v m (B t) < value v m (hold B p c u σ r) ∧
    value v m {h,g} < value v m (hold B p c u σ r) ∧
    value v m {h,e} < value v m (hold B p c u σ r) := by
  have sg := s.pure_pad (z:=e) (y:=g) hr rp src (.inl ⟨rfl,rfl⟩)
  have se := s.pure_pad (z:=g) (y:=e) hr rp src (.inr ⟨rfl,rfl⟩)
  have lift {a : G} (ha : a ∈ C) {w : ℝ} (high : v m h ≤ w)
      (whole : value v m (hold B p c u σ r) ≤ w) :
      Heads v m (insert a (hold B p c u σ r)) w := by
    obtain ⟨b,_,he⟩ := s.pure_slot hr rp
    unfold hold at whole ⊢
    rw [he] at whole ⊢
    exact pair_heads s.trial.nn ((s.highest.best m a ha).trans high)
      (by simpa only [value,sum_singleton] using whole)
  have hpaid : v m h ≤ value v m {h,g} := atom_le s.trial.nn m (by simp)
  have large : max (value v m (B t)) (value v m {h,g}) <
      value v m (hold B p c u σ r) := by
    apply lt_of_not_ge
    intro affordable
    obtain ⟨a,ha,high⟩ := sg.pressure rfl
    exact not_lt_of_ge (lift (s.active s.other) (hpaid.trans (le_max_right _ _))
      affordable a ha) high
  have tbound := (le_max_left _ _).trans_lt large
  refine ⟨tbound,(le_max_right _ _).trans_lt large,lt_of_not_ge ?_⟩
  intro affordable
  exact se.direct (tbound.le.trans affordable) (lift s.spare.mem
    (atom_le s.trial.nn m (by simp)) affordable)

theorem pure_shut (hr : Side v B t m r) (rp : σ r ≠ p)
    (src : SideSource v B t m (hold B p c u σ) r)
    (path : Walk (OnSide (Side v B t m) (Arc v (hold B p c u σ))) r i) :
    value v i {h,e} ≤ value v i (hold B p c u σ i) := by
  have se := s.pure_pad (z:=g) (y:=e) hr rp src (.inr ⟨rfl,rfl⟩)
  obtain ⟨large,high,_⟩ := s.pure_pressure hr rp src
  have gain := mono_value s.trial.nn m (subset_insert g (hold B p c u σ r))
  exact se.shut ((atom_le s.trial.nn m (show h ∈ ({h,g} : Finset G) by simp)).trans
    (high.le.trans gain)) (large.le.trans gain) path

/-- If the present mixed holder is the source, a strict buyer would
improve the very same two-ticket optimisation. In the other case a new
physical pad transfer, not an old-price Pareto comparison, applies. -/
theorem opposite (i : I) :
    value v i {e,u} ≤ value v i (hold B p c u σ i) := by
  by_cases hi : Side v B t m i
  · obtain ⟨r,hr,src,path⟩ := s.origin hi
    by_cases rp : σ r = p
    · have ok : Ticket B p u {e,u} :=
        ⟨e,c,s.arms.trans (pair_comm _ _),s.distinctArms.symm,rfl⟩
      exact s.chosen.switch_forbidden rp hr ok path
    have low := major_pair (z:=u) s.trial.nn (s.off_top s.other)
      (s.highest.best i u s.live_u)
    rw [pair_comm u e] at low
    exact low.trans (s.pure_shut hr rp src path)
  exact (s.mixed_old s.other hi).trans (s.chosen.gain i)

theorem active_pad (hr : Side v B t m r) (rp : σ r = p)
    (src : SideSource v B t m (hold B p c u σ) r) :
    Pad v C rank B p t m h u g c e σ r e g := by
  refine ⟨s,hr,.inl ⟨rfl,rfl⟩,?_⟩
  intro i _
  have id : insert e (hold B p c u σ r) = insert u (B p) := by
    rw [hold,seated_at rp,s.arms]
    ext a; simp only [mem_insert,mem_singleton]; tauto
  rw [id]
  apply pad_heads s.trial.nn s.pair ((s.psource i).trans (s.chosen.gain i))
  intro a ha
  rw [s.arms,mem_insert,mem_singleton] at ha
  rcases ha with ce|ee
  · subst a
    by_cases hi : Side v B t m i
    · have h' := src i hi
      rwa [hold,seated_at rp] at h'
    exact (s.mixed_old s.carried hi).trans (s.chosen.gain i)
  subst a
  exact s.opposite i

theorem high_pad (hi : Side v B t m i) :
    value v i {h,g} ≤ value v i (hold B p c u σ i) := by
  obtain ⟨r,hr,src,path⟩ := s.origin hi
  by_cases rp : σ r = p
  · exact (s.active_pad hr rp src).shut_g rfl path
  exact (s.pure_pad (z:=e) (y:=g) hr rp src (.inl ⟨rfl,rfl⟩)).shut_g rfl path

/-- The actual retained mixed ticket cannot be hypothetical: the
winning holder strictly prefers it to the original receipt. -/
theorem old_dispute : ∃ i, Side v B t m i ∧ σ i = p ∧
    value v i (B i) < value v i {c,u} := by
  have endk := σ.apply_symm_apply p
  exact ⟨σ.symm p,s.chosen.pre _ (by rw [endk]; exact s.root),endk,s.chosen.buyer endk⟩

theorem reaches_m : Walk (Arc v B) p m := by
  obtain ⟨i,hi,_,want⟩ := s.old_dispute
  apply (s.path hi).tail
  unfold Arc
  rw [s.topPair]
  exact want.trans_le (major_pair s.trial.nn s.hu (s.highest.best i c (s.active s.carried)))

/-- The optimised receipt at p is a bare, private label as soon as a
non-root X row strictly wanted h+g originally. -/
theorem first (hi : Side v B t m i) (ip : i ≠ p)
    (want : value v i (B i) < value v i {h,g}) :
    ∃ x, x ∉ C ∧ hold B p c u σ p = {x} ∧ B (σ p) = {x} ∧ σ p ≠ p ∧
      value v p (B p) < v p x ∧ (∀ l, l ≠ p → v l x ≤ value v l (B l)) ∧
      value v m (B t) < v m x ∧ value v m {h,g} < v m x ∧ value v m {h,e} < v m x := by
  have pos := s.positive ip want (s.high_pad hi)
  obtain ⟨x,xc,eq⟩ := s.pure (s.chosen.stays _ s.root) pos
  have first : hold B p c u σ p = {x} := by rw [hold,seated_off pos,eq]
  have src : SideSource v B t m (hold B p c u σ) p := by
    intro j _
    by_cases jp : j = p
    · rw [jp]
    rw [hold,seated_off pos]
    exact (s.private_price pos _ jp).trans (s.chosen.gain _)
  have press := s.pure_pressure s.root pos src
  have bid := (s.chosen.change p).resolve_left (fun l => pos l.1)
  have privateRow := s.private_price pos
  rw [first] at press
  rw [seated_off pos,eq] at bid
  rw [eq] at privateRow
  exact ⟨x,xc,first,eq,pos,by simpa only [value,sum_singleton] using bid,
    by simpa only [value,sum_singleton] using privateRow,
    by simpa only [value,sum_singleton] using press⟩

end Remount

#print axioms Remount.high_pad
#print axioms Remount.first
end EFXNPlusFive.CommonOutside
