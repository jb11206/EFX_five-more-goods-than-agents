import EFXNPlusFive.CommonPeakReturn

/-! [1482] The same physical three-slot menu serves the positive and
stationary remounts. The original T whole price must still be paid:
only its two-atom subsets have been shown cheap. -/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P H : Finset G} {B : I → Finset G}
  {h u g c e w x : G} {p t m i : I} {rank : I → ℕ} {σ : Equiv.Perm I}

namespace Remount
variable (s : Remount v C rank B p t m h u g c e σ)
include s

theorem pays_pool {a : ℝ} (whole : value v i (B t) ≤ a)
    (each : ∀ x ∈ B t, value v i (alt (B t) x g) ≤ a) :
    Heads v i (insert g (B t)) a := by
  intro z hz
  by_cases zg : z = g
  · rw [zg,erase_insert (s.spare.free t)]
    exact whole
  rw [erase_insert_of_ne (Ne.symm zg)]
  exact each _ ((mem_insert.mp hz).resolve_left zg)

theorem current_pool (i : I) :
    v i h ≤ value v i (hold B p c u σ i) ∧
    Heads v i (insert g (B t)) (value v i (hold B p c u σ i)) := by
  have gain := s.chosen.gain i
  refine ⟨(s.paid.paid i h s.highest.label).trans gain,s.pays_pool ((s.tsource i).trans gain) ?_⟩
  intro x hx
  by_cases ti : Home v B t i
  · exact (s.alternate_shut s.g_paid hx i ti).trans gain
  exact (s.cheap_alt (s.reaches_outside ti) hx).le.trans (s.exterior_high ti)

theorem new_pool {a : ℝ} (path : Home v B p i)
    (bound : max (value v i (B t)) (value v i {h,g}) ≤ a) :
    v i h ≤ a ∧ Heads v i (insert g (B t)) a := by
  have hi := (le_max_right _ _).trans bound
  exact ⟨(atom_le s.trial.nn i (by simp)).trans hi,
    s.pays_pool ((le_max_left _ _).trans bound) (fun _ hx => (s.cheap_alt path hx).le.trans hi)⟩

theorem finish_menu (parts : Parts C P (insert g (B t)) H)
    (pc : P.card = 2) (hc : H.card = 2) (ρ : Equiv.Perm I)
    (pay : let D := board B p t m P (insert g (B t)) H
      max (value v p (B t)) (value v p {h,g}) ≤ value v p (D (ρ p)) ∧
      max (value v m (B t)) (value v m {h,g}) ≤ value v m (D (ρ m)) ∧
      ∀ i, i ≠ p → i ≠ m → value v i (hold B p c u σ i) ≤ value v i (D (ρ i))) : False := by
  let D := board B p t m P (insert g (B t)) H
  obtain ⟨pp,mp,other⟩ := pay
  apply s.trial.no
  apply board_finish s.trial.nn s.paid parts ρ
  intro i
  change Buys _ _ _ _ i (value v i (D (ρ i)))
  have bound : v i h ≤ value v i (D (ρ i)) ∧
      Heads v i (insert g (B t)) (value v i (D (ρ i))) := by
    by_cases ip : i = p
    · subst i; exact s.new_pool .refl pp
    by_cases im : i = m
    · subst i; exact s.new_pool s.reaches_m mp
    have gain := other i ip im
    obtain ⟨high,heads⟩ := s.current_pool i
    exact ⟨high.trans gain,fun y hy => (heads y hy).trans gain⟩
  have a := s.reverse_setup s.reaches_m
  exact ⟨fun y hy => (a.pair_heads_at parts.swap.core_middle pc i y hy).trans bound.1,
    bound.2,fun y hy => (a.pair_heads_at parts.core_right hc i y hy).trans bound.1⟩

theorem p_arm (hw : w ∈ B p) :
    max (value v p (B t)) (value v p {h,g}) ≤ value v p {h,w} := by
  obtain ⟨y,wy,arms⟩ := split_pair s.pair hw
  have yc := s.active (show y ∈ B p by simp [arms])
  have cap := s.highest.mixed yc wy.symm (s.off_top hw) p
  apply max_le
  · apply le_trans (s.tsource p)
    rw [arms,pair_comm w y]
    exact cap
  rw [pair_comm h g,pair_comm h w]
  exact swap_price s.hg.symm (s.off_top hw).symm (s.spare_at_pair (by simp) s.pair hw)

theorem p_menu (stay : σ p = p) (hw : w ∈ insert u (B p)) :
    max (value v p (B t)) (value v p {h,g}) ≤ value v p {h,w} := by
  rcases mem_insert.mp hw with wu|wp
  · rw [wu]
    have high := s.high_pad s.root
    rw [hold,seated_at stay] at high
    exact (max_le ((s.tsource p).trans (s.chosen.buyer stay).le) high).trans
      (major_pair s.trial.nn s.hu (s.highest.best p c (s.active s.carried)))
  exact s.p_arm wp

end Remount
#print axioms Remount.finish_menu
#print axioms Remount.p_menu
end EFXNPlusFive.CommonOutside
