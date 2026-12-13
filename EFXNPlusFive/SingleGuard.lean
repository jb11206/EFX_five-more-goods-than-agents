import EFXNPlusFive.SingleInitial

/-! The guard for the three-single market. The predecessor can be
below its old receipt. Only the original core maximum and the one
disputed pair are charged there and at the reserve. -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous.Single.Frame
open Finset Quartet ProtectedStop

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {R P : Finset G}

variable (s : Frame v C ρ B h c d p i k j u b x y f z)
include s

set_option maxHeartbeats 650000 in
theorem guard_split (lm : l = y ∧ m = z ∨ l = z ∧ m = y)
    (lowU : ∀ r, r = ρ ∨ r = i → value v r {x,y,z} < v r h)
    (lowN : ∀ r, r = ρ ∨ r = i → value v r {y,b,z} < v r h)
    (shape : R = {x,b,l} ∧ P = {h,m} ∨ R = {h,m} ∧ P = {x,b,l})
    (rpay : max (v ρ h) (value v ρ {x,b}) ≤ value v ρ R)
    (ipay : max (v i h) (value v i {x,b}) ≤ value v i P) : False := by
  obtain ⟨w,fw⟩ := s.V
  obtain ⟨t,ut⟩ := s.flip.U
  let F (r : I) := if r = ρ ∨ r = i then max (v r h) (value v r {x,b}) else value v r (B r)
  have hold (r : I) (rn : r ≠ ρ) : F r ≤ value v r (B r) := by
    by_cases ri : r = i
    · simp only [F,ri,or_true,ite_true]
      exact max_le (s.deck.paid i h s.deck.peak.1) (s.safeB _ s.inr)
    · simp [F,rn,ri]
  have floor (r : I) (g : G) (gc : g ∈ C) : v r g ≤ F r := by
    dsimp [F]
    split
    · rename_i e
      apply le_max_of_le_left
      rcases e with rfl|rfl
      · exact s.deck.peak.2 g gc
      · exact s.highI.2 g gc
    · exact s.deck.paid r g gc
  have sure {D : Finset G}
      (guard : ∀ r, r = ρ ∨ r = i → value v r D ≤ v r h)
      (rest : ∀ r, r ≠ ρ → value v r D ≤ value v r (B r)) :
      ∀ r, value v r D ≤ F r := by
    intro r
    by_cases hr : r = ρ ∨ r = i
    · rw [show F r = _ from ite_eq_left hr]
      exact le_max_of_le_left (guard r hr)
    · rw [show F r = _ from ite_eq_right hr]
      exact rest r (fun e => hr (Or.inl e))
  have hb (r : I) : value v r {x,b} ≤ F r := by
    dsimp [F]
    split
    · exact le_max_right _ _
    · rename_i h'
      exact s.safeB _ (fun e => h' (Or.inl e))
  have hy : Safe v F {x,b,l} ∧ Safe v F {h,m} := by
    rcases lm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨safe_three s.bx.symm s.xy s.by' hb
        (sure (fun r hr => (v_mono v s.nn r (pair_subset (by simp) (by simp))).trans
          (lowU r hr).le) s.safeXY)
        (sure (fun r hr => (v_mono v s.nn r (pair_subset (by simp) (by simp))).trans
          (lowN r hr).le) s.safeBY),
        safe_packet_floor s.nn s.deck.peak.1 floor (packet_pair s.deck.peak.1 s.zC s.zh.symm)⟩
    · exact ⟨safe_three s.bx.symm s.xz s.bz hb
        (sure (fun r hr => (v_mono v s.nn r (pair_subset (by simp) (by simp))).trans
          (lowU r hr).le) s.safeZ)
        (sure (fun r hr => (v_mono v s.nn r (pair_subset (by simp) (by simp))).trans
          (lowN r hr).le) s.safeBZ),
        safe_packet_floor s.nn s.deck.peak.1 floor (packet_pair s.deck.peak.1 s.yC s.yh.symm)⟩
  have hboth : Safe v F R ∧ Safe v F P := by
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hy
    · exact hy.symm
  apply s.no
  refine s.deck.fill3_floor s.nn s.clear s.inr s.knr s.jnr s.inr fw.away ut.away
    .refl fw.path ut.path (Or.inr (fw.exclude s.srcI s.ik)) (Or.inr (ut.exclude s.srcI s.ij))
    (Or.inr (ut.exclude s.srcK s.kj)) F floor hold
    (by simpa [F] using rpay) (by simpa [F] using ipay) ((hold w fw.away).trans fw.gain.le)
    ((hold t ut.away).trans ut.gain.le) ?_ hboth.1 hboth.2
    (safe_packet_floor s.nn s.deck.peak.1 floor (packet_pair s.fC s.deck.pc s.fc))
    (safe_packet_floor s.nn s.deck.peak.1 floor (packet_pair s.uC s.deck.pd s.ud))
  intro g
  rw [s.frame_stock,mark_two s.fc,mark_two s.ud]
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases lm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    first | rw [mark_three s.bx.symm s.xy s.by',mark_two s.zh.symm]
          | rw [mark_three s.bx.symm s.xz s.bz,mark_two s.yh.symm]
    omega

/-- The disputed pair is strictly below the reserve maximum as soon
as either of the two possible choosers can cover it by h and one of
the two remaining arms. No restriction is used on the price of the
unexposed arm at the other chooser. -/
theorem guarded_core
    (lowU : ∀ r, r = ρ ∨ r = i → value v r {x,y,z} < v r h)
    (lowN : ∀ r, r = ρ ∨ r = i → value v r {y,b,z} < v r h)
    (Gtest : value v i {x,b} ≤ v i h + max (v i y) (v i z) ∨
      value v ρ {x,b} ≤ v ρ h + max (v ρ y) (v ρ z)) :
    value v ρ {x,b} < v ρ h := by
  have choose (r : I) (price : value v r {x,b} ≤ v r h + max (v r y) (v r z)) :
      ∃ l m, (l = y ∧ m = z ∨ l = z ∧ m = y) ∧
        max (v r h) (value v r {x,b}) ≤ value v r {h,m} := by
    rcases le_total (v r y) (v r z) with yz | zy
    · rw [max_eq_right yz] at price
      exact ⟨y,z,Or.inl ⟨rfl,rfl⟩,max_le (in_packet s.nn _ (by simp))
        (by rwa [v_two v _ s.zh.symm])⟩
    · rw [max_eq_left zy] at price
      exact ⟨z,y,Or.inr ⟨rfl,rfl⟩,max_le (in_packet s.nn _ (by simp))
        (by rwa [v_two v _ s.yh.symm])⟩
  have high (r : I) (price : v r h ≤ value v r {x,b}) (l : G) :
      max (v r h) (value v r {x,b}) ≤ value v r {x,b,l} := by
    rw [max_eq_right price]
    exact v_mono v s.nn r (pair_subset (by simp) (by simp))
  by_contra! fail
  have fi : value v i {x,b} ≤ v i h + max (v i y) (v i z) := by
    rcases Gtest with yes | right
    · exact yes
    by_contra! bad
    have le : v i h ≤ value v i {x,b} :=
      (le_add_of_nonneg_right (le_max_of_le_left (s.nn i y))).trans bad.le
    obtain ⟨l,m,lm,paid⟩ := choose ρ right
    exact s.guard_split lm lowU lowN (Or.inr ⟨rfl,rfl⟩) paid (high i le l)
  obtain ⟨l,m,lm,paid⟩ := choose i fi
  exact s.guard_split lm lowU lowN (Or.inl ⟨rfl,rfl⟩) (high ρ fail l) paid

theorem guarded
    (Gtest : value v i {x,b} ≤ v i h + max (v i y) (v i z) ∨
      value v ρ {x,b} ≤ v ρ h + max (v ρ y) (v ρ z)) :
    value v ρ {x,b} < v ρ h := by
  refine s.guarded_core ?_ ?_ Gtest
  · rintro r (rfl|rfl)
    · exact s.U_reserve
    · exact s.U_cone .refl
  · rintro r (rfl|rfl)
    · exact s.N_reserve
    · exact s.N_cone .refl

end EFXNPlusFive.Homogeneous.Single.Frame
