import EFXNPlusFive.CommonDepositLead

/-! [1231] §3 and [1236] §2. Absent a positive inside start the old t row itself pays the entire four-head demand. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

variable {ρ : Equiv.Perm I} {l : I} {f n : G} {M K T : Finset G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem no_positive (prot : R0.Protection) (none : ¬ ∃ d f, Starting v O t m a u d f) :
    value v t {h,z} < value v t {a,u} := by
  apply lt_of_not_ge
  intro cheap
  let E := insert u (O p)
  have sz : E.card = 3 := by
    have up : u ∉ O p := fun hu => R0.distinct_pu hu rfl
    unfold E;rw [card_insert_of_notMem up,R0.pair]
  have high := (R0.setup.cap p).trans (mono_value R0.trial.nn p (subset_insert u (O p)))
  have mp : v m h ≤ value v m {w} := by simpa only [value,sum_singleton] using R0.mh
  have bare (l : I) {H : Finset G} : Heads v l {w} (value v l H) :=
    bare_heads (sum_nonneg fun _ _ => R0.trial.nn _ _)
  refine R0.centre (P := E) (M := {w}) (fun l hl => ?_) (by rw [sz,card_singleton])
    high mp (bare _) (by simpa only [value,sum_singleton] using prot.he) ⟨bare _,?_⟩ ?_
  · rcases mem_insert.mp hl with eq|mem
    · exact .inr (mem_singleton.mpr eq)
    exact .inl mem
  · apply pad_heads R0.trial.nn R0.pair ((R0.psource t).trans R0.t_bound.le)
    intro c cp
    rw [R0.pp] at cp
    rcases mem_insert.mp cp with eq|eq
    · rwa [eq]
    rw [mem_singleton.mp eq]
    exact (prot.other t .refl).trans R0.t_bound.le
  intro l away
  refine ⟨bare _,pad_heads R0.trial.nn R0.pair ((R0.psource l).trans (R0.pose.rise l)) ?_⟩
  intro c cp
  simp only [mem_insert,mem_singleton,not_or] at away
  by_cases tl : Home v O t l
  · apply le_trans _ (R0.pose.rise l)
    rw [R0.pp] at cp
    rcases mem_insert.mp cp with eq|eq
    · rw [eq]
      exact le_of_not_gt fun bid => none (Starting.of_claim R0.toTwoLow R0.ap ⟨tl,away.2⟩ bid)
    rw [mem_singleton.mp eq];exact prot.other _ tl
  exact prot.mixed l ⟨away.1,tl⟩ c cp

theorem forced_a (prot : R0.Protection) (none : ¬ ∃ d f, Starting v O t m a u d f) :
    value v t (O t) < value v t {a,u} ∧ v t h ≤ value v t {a,u} ∧
      Heads v t (ArmPool O t b g z) (value v t {a,u}) := by
  have gain := R0.t_bound.trans (R0.no_positive prot none)
  exact ⟨gain,(R0.setup.cap t).trans gain.le,Heads.raise (R0.home_heads R0.initial t .refl) gain.le⟩

end Rivals
#print axioms Rivals.no_positive
#print axioms Rivals.forced_a
end
end EFXNPlusFive.CommonTopMenu
