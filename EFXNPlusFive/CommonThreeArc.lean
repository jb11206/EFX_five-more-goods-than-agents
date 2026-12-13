import EFXNPlusFive.CommonThreeZ
import EFXNPlusFive.CommonDepositBank
import EFXNPlusFive.CommonRivalHeads

/-! On the unchanged interior side no external arc enters the
predecessors of the mixed terminal. For arbitrary interior remounts
at the original floor, no arc returns to X. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M U F : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s α : G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem original_j (tr : Home v O t r) : value v r {b,x,g} ≤ value v r (O r) := by
  have sub : ({b,x,g} : Finset G) ⊆ insert b (Alt O t g z) := by
    rw [R0.alt_eq];simp [insert_subset]
  exact R0.cross_guard R0.initial sub (by rw [R0.j_size];decide) R0.j_old r tr

theorem Switch.no_back (turn : R0.Switch V ρ l)
    (same : ∀ r, InX v O p t r → W r = V r)
    (keep : ∀ r, OffThree p t m r → value v r (O r) ≤ value v r (W r)) :
    ∀ d n, OffThree p t m d → InX v O p t n → Arc v W d n → InX v O p t d := by
  intro d n od xn edge
  refine ⟨od.1.1,?_⟩
  intro td
  have low : value v d (O d) < value v d (V n) := by
    rw [←same n xn];exact lt_of_le_of_lt (keep d od) edge
  by_cases np : ρ n = p
  · rw [turn.pose.left np] at low
    exact (R0.original_j td).not_gt low
  have away := turn.pose.frozen.out xn.2
  have nm : ρ n ≠ m := fun eq => away (eq.symm ▸ R0.inside)
  rw [turn.pose.aside np nm] at low
  exact away (td.tail low)

theorem Switch.clear_Z (turn : R0.Switch V ρ l)
    (same : ∀ r, InX v O p t r → W r = V r)
    (keep : ∀ r, OffThree p t m r → value v r (O r) ≤ value v r (W r))
    (inside : Clear (OnSide (InsideY v O t m) (Arc v W))) :
    Clear (OnSide (OffThree p t m) (Arc v W)) := by
  have outside : Clear (OnSide (InX v O p t) (Arc v W)) := by
    intro L ne
    obtain ⟨r,rl,src⟩ := turn.pose.clear L ne
    refine ⟨r,rl,?_⟩
    intro d dl edge
    have buy := edge.2.2
    rw [Arc,same d edge.1,same r edge.2.1] at buy
    exact src d dl ⟨edge.1.2,edge.2.1.2,buy⟩
  apply three_clear outside inside _ (Switch.no_back R0 turn same keep)
  intro i oi
  by_cases ti : Home v O t i
  · exact .inr ⟨ti,oi.2,oi.1.2⟩
  exact .inl ⟨oi.1.1,ti⟩

theorem Switch.original_clear (turn : R0.Switch V ρ l) :
    Clear (OnSide (OffThree p t m) (Arc v V)) := by
  apply Switch.clear_Z R0 turn (fun _ _ => rfl) (fun i _ => turn.pose.rise i)
  intro L ne
  obtain ⟨r,rl,src⟩ := R0.trial.clear L ne
  refine ⟨r,rl,?_⟩
  intro d dl edge
  have buy := edge.2.2
  rw [Arc,turn.pose.home d edge.1.1,turn.pose.home r edge.2.1.1] at buy
  exact src d dl buy

theorem Switch.leads_prev (turn : R0.Switch V ρ l) (prot : R0.Protection)
    (step : OnSide (OffThree p t m) (Arc v V) r d)
    (yes : Leads v O t m a u d) : Leads v O t m a u r := by
  obtain ⟨od,n,yn,path,claim⟩ := yes
  have jump := step.2.2
  rw [Arc,turn.pose.home d od.1] at jump
  have tr : Home v O t r := by
    by_contra outside
    have charge := prot.labels r ⟨step.1.1.1,outside⟩ d ⟨od,n,yn,path,claim⟩
    exact (charge.trans (turn.rise r)).not_gt jump
  have yr : InsideY v O t m r := ⟨tr,step.1.2,step.1.1.2⟩
  rw [turn.pose.home r tr] at jump
  exact ⟨yr,n,yn,path.head ⟨yr,od,jump⟩,claim⟩

theorem Switch.leads_start (turn : R0.Switch V ρ l) (lead : Leads v O t m a u r)
    (bare : V r = {s})
    (src : ∀ i, OffThree p t m i → v i s ≤ value v i (V i)) :
    Starting v O t m a u r s := by
  have yr := lead.1
  have old := (turn.pose.home r yr.1).symm.trans bare
  have no : ¬ Home v O m r := by
    obtain ⟨_,n,_,path,bid⟩ := lead
    have ori : Home v O r n := by
      clear bid
      induction path with
      | refl => exact .refl
      | tail _ edge ih => exact (ih edge.1).tail edge.2.2
    exact fun mr => (R0.mixed_buyer R0.ap bid).2.1 (mr.trans ori)
  have paid (n) (tn : Home v O t n) (nt : n ≠ t) : v n s ≤ value v n (O n) := by
    by_cases nm : n = m
    · rw [nm]
      apply le_of_not_gt
      intro high
      apply no
      exact .single (by simpa only [Arrow,old,value,sum_singleton] using high)
    have px := src n (R0.y_off ⟨tn,nt,nm⟩)
    rwa [turn.pose.home n tn] at px
  refine ⟨lead,old,?_,paid⟩
  have path := yr.1
  cases path with
  | refl => exact (yr.2.1 rfl).elim
  | @tail n _ tn nr =>
    have high : value v n (O n) < v n s := by simpa only [Arrow,old,value,sum_singleton] using nr
    by_cases nt : n = t
    · rwa [nt] at high
    exact ((paid n tn nt).not_gt high).elim

end Rivals
end EFXNPlusFive.CommonTopMenu
