import EFXNPlusFive.CommonConeMenu
import EFXNPlusFive.CommonPlainPair
import EFXNPlusFive.CommonTopBridge
import EFXNPlusFive.CommonTopHighP

/-! The first disputed head after installing an alternate is an
actual cross-arm pair. It can only be supplied by the active ticket.
The vacated ticket is therefore paid in full at the current receipts. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

namespace InsideGate
variable (S : InsideGate v C rank O p t m h u g)
include S

theorem arms : ∃ a b, O p = {a,b} ∧ a ≠ b ∧ Wants v O t {a,g} := by
  obtain ⟨a,ha,i,ti,_,_,bid,_⟩ := S.toTwoLow.layout.low_sources.2.2
  obtain ⟨b,ab,pp⟩ := split_pair S.pair ha
  exact ⟨a,b,pp,ab,i,ti,bid⟩

theorem side_parts (hz : z ∈ O t) (pp : O p = {a,b}) (ab : a ≠ b) :
    Parts C {a,z} (insert b (Alt O t g z)) (O m) := by
  have hb : b ∈ O p := by rw [pp];simp
  have whole := S.parts hz
  rw [pp,show ({z,a,b} : Finset G) = {b,a,z} by ext;simp only [mem_insert,mem_singleton];tauto] at whole
  exact whole.back (show b ∉ ({a,z} : Finset G) by simp [ab.symm,S.distinct_pt hb hz])

theorem arm_pay (pp : O p = {a,b}) (rise : Rise v O A) (paidA : Whole v A {a,z})
    (paidB : Whole v O {b,z}) : Early.Guarded v A (insert z (O p)) := by
  intro i
  apply pad_heads S.trial.nn S.pair ((S.psource i).trans (rise i))
  intro c hc
  rw [pp] at hc
  rcases mem_insert.mp hc with rfl|eq
  · exact paidA i
  rw [mem_singleton.mp eq]
  exact (paidB i).trans (rise i)

theorem first_move (hz : z ∈ O t) (pp : O p = {a,b}) (ab : a ≠ b)
    (want : Wants v O t {a,g}) (D : Pose v O p t m (Alt O t g z) (O m) A σ)
    (bad : ¬ Early.Guarded v A (insert z (O p))) :
    Whole v A (Alt O t g z) ∧
      ∃ i, ¬ Home v O t i ∧ value v i (A i) < value v i {a,z} ∧
        OuterSource v O t A (σ.symm p) ∧ Walk (Away v O t A) (σ.symm p) i := by
  have ha : a ∈ O p := by rw [pp];simp
  have hb : b ∈ O p := by rw [pp];simp
  have miss : ¬ Whole v A {a,z} :=
    fun pay => bad (S.arm_pay pp D.rise pay (S.opposite_arm hz ha hb ab want D))
  unfold Whole at miss
  push Not at miss
  obtain ⟨i,bid⟩ := miss
  have sub : ({a,z} : Finset G) ⊂ insert z (O p) := by
    refine ⟨insert_subset (mem_insert_of_mem ha) (singleton_subset_iff.mpr (mem_insert_self _ _)),?_⟩
    exact fun e => (show b ∉ ({a,z} : Finset G) by simp [ab.symm,S.distinct_pt hb hz])
      (e (mem_insert_of_mem hb))
  obtain ⟨off,src,path⟩ := S.active_path S.inside S.mixed D (S.parts hz)
    (by rw [S.alt_three hz];decide) (guard_up (S.alt_heads hz) D.rise) (.inl (S.alt_heads hz))
    sub (card_pair (S.distinct_pt ha hz)).ge
    (guard_up (S.pair_guarded (S.pc ha) (S.tc hz)) D.rise) bid
  exact ⟨(S.alt_home hz).source D.home src (D.left (σ.apply_symm_apply p)),i,off,bid,src,path⟩

theorem cross_arm (hz : z ∈ O t) (pp : O p = {a,b}) (ab : a ≠ b)
    (want : Wants v O t {a,g}) (D : Pose v O p t m (Alt O t g z) (O m) A σ)
    (bad : ¬ Early.Guarded v A (insert z (O p))) :
    ∃ B τ, Pose v O p t m {a,z} (O m) B τ ∧
      Slide v O t A B (σ.symm p) {a,z} ∧ Whole v B (Alt O t g z) := by
  obtain ⟨pay,i,off,bid,_,path⟩ := S.first_move hz pp ab want D bad
  obtain ⟨B,act⟩ := give D.clear path off bid
  obtain ⟨τ,E⟩ := D.shift_left (σ.apply_symm_apply p) act
  exact ⟨B,τ,E,act,fun j => (pay j).trans (act.better.rise j)⟩

theorem seed (D : Pose v O p t m P (O m) A σ) (sub : P ⊆ Q) :
    ∃ j, ¬ Home v O t j ∧ value v j (O j) ≤ value v j Q := by
  let j := σ.symm p
  have jp : σ j = p := σ.apply_symm_apply p
  have low := D.rise j
  rw [D.left jp] at low
  exact ⟨j,fun tj => S.outside ((D.frozen j tj).symm.trans jp ▸ tj),
    low.trans (mono_value S.trial.nn j sub)⟩

end InsideGate
#print axioms InsideGate.cross_arm
#print axioms InsideGate.seed
end
end EFXNPlusFive.CommonTopMenu
