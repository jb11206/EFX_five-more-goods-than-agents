import EFXNPlusFive.CommonDeal

/-!
# The pad menu on the outside remount

All moves start at the winning mixed receipt vector. The t path can
still be used because it is disjoint from the changed side. The X path
uses the *new* strict graph. They are alternatives, never simultaneous
operations on the same slot.
-/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk Clear Route)

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {B : I → Finset G}
  {rank : I → ℕ} {h u g c e x y z : G} {p t m i j r l k : I} {σ : Equiv.Perm I}

structure Pad (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (B : I → Finset G) (p t m : I) (h u g c e : G) (σ : Equiv.Perm I)
    (r : I) (z y : G) : Prop extends Remount v C rank B p t m h u g c e σ where
  side : Side v B t m r
  orient : (z = e ∧ y = g) ∨ (z = g ∧ y = e)
  paidPad : ∀ i, i ≠ m →
    Heads v i (insert z (hold B p c u σ r)) (value v i (hold B p c u σ i))

namespace Pad
variable (s : Pad v C rank B p t m h u g c e σ r z y)
include s

theorem old_pay (i : I) (im : i ≠ m) :
    BuysPad v h (B t) (insert z (hold B p c u σ r)) i (value v i (hold B p c u σ i)) :=
  ⟨(s.paid.paid i h s.highest.label).trans (s.chosen.gain i),
    fun a ha => (s.paid.efx i t a ha).trans (s.chosen.gain i),s.paidPad i im⟩

theorem keeps (i : I) (im : i ≠ m) :
    value v i (hold B p c u σ i) ≤ value v i (award B p r m c u z h y σ i) := by
  unfold award
  by_cases ir : i = r
  · rw [ir,dealt_r]
    exact mono_value s.trial.nn r (subset_insert _ _)
  rw [dealt_off ir im]

omit [Fintype I] [Fintype G] s in
theorem contains (a : I) (am : a ≠ m) :
    hold B p c u σ a ⊆ award B p r m c u z h y σ a := by
  unfold award
  by_cases ar : a = r
  · rw [ar,dealt_r]
    exact subset_insert _ _
  rw [dealt_off ar am]
  
theorem direct (big : value v m (B t) ≤ value v m {h,y}) :
    ¬ Heads v m (insert z (hold B p c u σ r)) (value v m {h,y}) := by
  intro head
  apply s.finish_pad s.side s.orient (Equiv.refl I)
  intro a
  change BuysPad _ _ _ _ _ (value v a (award B p r m c u z h y σ a))
  by_cases am : a = m
  · rw [am,award,dealt_m s.side.not_m]
    exact ⟨atom_le s.trial.nn m (by simp),heads_of_ge s.trial.nn big,head⟩
  exact (s.old_pay a am).mono (s.keeps a am)

/-- Send m the starting slot of the path and the terminal the h pair.
The fixed point at m and injectivity certify that no other row can take
either of the two distinguished slots. -/
theorem shift (ρ : Equiv.Perm I) (target : ρ k = l) (fixed : ρ m = m)
    (step : ∀ a, a ≠ k → value v a (hold B p c u σ a) ≤ value v a (hold B p c u σ (ρ a)))
    (bid : value v k (hold B p c u σ k) ≤ value v k {h,y})
    (pay : BuysPad v h (B t) (insert z (hold B p c u σ r)) m
      (value v m (award B p r m c u z h y σ l))) : False := by
  let τ := ρ.trans (Equiv.swap l m)
  have tk : τ k = m := by simp [τ,target]
  have tm : τ m = l := by simp [τ,fixed]
  apply s.finish_pad s.side s.orient τ
  intro a
  by_cases am : a = m
  · rw [am,tm]
    exact pay
  apply (s.old_pay a am).mono
  by_cases ak : a = k
  · rw [ak,tk,award,dealt_m s.side.not_m]
    exact bid
  have al : ρ a ≠ l := fun eq => ak (ρ.injective (eq.trans target.symm))
  have notm : ρ a ≠ m := fun eq => am (ρ.injective (eq.trans fixed.symm))
  have eq : τ a = ρ a := Equiv.swap_apply_of_ne_of_ne al notm
  rw [eq]
  exact (step a ak).trans (mono_value s.trial.nn a (contains _ notm))

/-- T wins at m. Use the old t path, including its length-zero case. -/
theorem taking_T (yg : y = g) (big : value v m {h,y} ≤ value v m (B t)) :
    ¬ Heads v m (insert z (hold B p c u σ r)) (value v m (B t)) := by
  intro head
  obtain ⟨a,ta,want⟩ := s.buyer
  obtain ⟨ρ,hρ⟩ := Quartet.route s.trial.clear ta
  have fixed : ρ m = m := by
    by_contra move
    exact s.separation (hρ.along _ move).1
  have tm := (CommonTopMenu.distinct s.paid).2.2
  have same (j : I) (path : Walk (Arc v B) t j) : hold B p c u σ j = B j :=
    s.old (fun hj => hj.1 path)
  apply s.shift ρ hρ.endslot fixed
  · intro b ba
    rcases hρ.loose b ba with eq|edge
    · rw [eq]
    have move : ρ b ≠ b := fun eq => Quartet.no_loop s.trial.clear .refl (eq ▸ edge)
    have first := (hρ.along _ move).1
    rw [same b first,same _ (first.tail edge)]
    exact le_of_lt edge
  · rw [same a ta,yg]; exact want.le
  rw [award,dealt_off s.side.not_t.symm tm,same t .refl]
  exact ⟨(atom_le s.trial.nn m (show h ∈ ({h,y} : Finset G) by simp)).trans big,
    self_heads s.trial.nn m _,head⟩

/-- All three direct choices are checked in their own price vector. -/
theorem pressure (yg : y = g) :
    ∃ a ∈ insert z (hold B p c u σ r),
      max (value v m (B t)) (value v m {h,y}) <
        value v m ((insert z (hold B p c u σ r)).erase a) := by
  by_contra miss
  have cap : Heads v m (insert z (hold B p c u σ r))
      (max (value v m (B t)) (value v m {h,y})) :=
    fun a ha => le_of_not_gt (fun h' => miss ⟨a,ha,h'⟩)
  rcases le_total (value v m (B t)) (value v m {h,y}) with big|big
  · rw [max_eq_right big] at cap
    exact s.direct big cap
  rw [max_eq_left big] at cap
  exact s.taking_T yg big cap

/-- Once the padded receipt buys h and T at m, no new X path from its
unextended holder reaches a buyer of the complementary h pair. -/
theorem shut (high : v m h ≤ value v m (insert z (hold B p c u σ r)))
    (large : value v m (B t) ≤ value v m (insert z (hold B p c u σ r)))
    (path : Walk (OnSide (Side v B t m) (Arc v (hold B p c u σ))) r i) :
    value v i {h,y} ≤ value v i (hold B p c u σ i) := by
  apply le_of_not_gt
  intro want
  obtain ⟨ρ,hρ⟩ := Quartet.route s.chosen.clear path
  have fixed : ρ m = m := by
    by_contra move
    exact (OnSide.forward (hρ.along _ move).1 s.side).2 .refl
  apply s.shift ρ hρ.endslot fixed _ want.le
  · rw [award,dealt_r]
    exact ⟨high,heads_of_ge s.trial.nn large,self_heads s.trial.nn m _⟩
  intro a ai
  rcases hρ.loose a ai with eq|edge
  · rw [eq]
  exact le_of_lt edge.2.2

theorem shut_g (yg : y = g)
    (path : Walk (OnSide (Side v B t m) (Arc v (hold B p c u σ))) r i) :
    value v i {h,y} ≤ value v i (hold B p c u σ i) := by
  obtain ⟨a,_,high⟩ := s.pressure yg
  have total := high.le.trans (mono_value s.trial.nn m (erase_subset a _))
  exact s.shut ((atom_le s.trial.nn m (show h ∈ ({h,y} : Finset G) by simp)).trans
    ((le_max_right _ _).trans total)) ((le_max_left _ _).trans total) path

end Pad
#print axioms Pad.pressure
#print axioms Pad.shut_g
end EFXNPlusFive.CommonOutside
