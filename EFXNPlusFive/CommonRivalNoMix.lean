import EFXNPlusFive.CommonRivalFinale
import EFXNPlusFive.CommonDepositNone

/-! No interior demand for the mixed pair. The first high pair is
below it at t; all deletion heads of the alternate terminal a+u+z
are priced by the mixed pair and h+z alone. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}
variable {V : I → Finset G} {l n o : I} {f L pad : G} {π : Equiv.Perm I}
variable {D U T : Finset G} {α : G} {ρ : Equiv.Perm I}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0


theorem nomix_t (prot : R0.Protection)
    (noA : ∀ r, InsideY v O t m r → value v r {a,u} ≤ value v r (O r)) :
    value v t {h,z} ≤ value v t {a,u} := by
  apply le_of_lt
  apply R0.no_positive prot
  rintro ⟨_,_,start⟩
  obtain ⟨l,yl,_,bid⟩ := start.path.2
  exact (noA l yl).not_gt bid

theorem nomix_all (prot : R0.Protection)
    (noA : ∀ r, InsideY v O t m r → value v r {a,u} ≤ value v r (O r))
    (os : OffThree p t m s) (cp : c ∈ O p) :
    value v s {c,u} ≤ value v s (A s) := by
  by_cases ts : Home v O t s
  · rw [R0.pose.home s ts]
    rw [R0.pp] at cp
    rcases mem_insert.mp cp with eq|eq
    · rw [eq];exact noA s ⟨ts,os.2,os.1.2⟩
    rw [mem_singleton.mp eq];exact prot.other s ts
  exact prot.mixed s ⟨os.1.1,ts⟩ _ cp

theorem nomix_E (prot : R0.Protection)
    (noA : ∀ r, InsideY v O t m r → value v r {a,u} ≤ value v r (O r))
    (os : OffThree p t m s) : Heads v s (insert u (O p)) (value v s (A s)) :=
  pad_heads R0.trial.nn R0.pair ((R0.psource s).trans (R0.pose.rise s))
    (fun _ cp => R0.nomix_all prot noA os cp)

theorem n_guard {cst : ℝ} (mix : value v s {a,u} ≤ cst) (high : value v s {h,z} ≤ cst) :
    Heads v s {z,a,u} cst := by
  apply pad_heads R0.trial.nn (card_pair R0.cu) mix
  intro c hc
  have cc := R0.j_stock.core_middle hc
  exact (major_pair R0.trial.nn (R0.hz_ne R0.zt) (R0.highest.best s c cc)).trans high

theorem n_at_m : Heads v m {z,a,u} (v m w) := by
  have bill := R0.m_E b (mem_insert_of_mem R0.bp)
  have ub := (R0.distinct_pu R0.bp).symm
  rw [R0.pp, erase_insert_of_ne ub, erase_insert_of_ne R0.ab, erase_singleton,
    insert_empty_eq,pair_comm] at bill
  exact R0.n_guard bill (R0.dear (.inr rfl)).le

theorem n_parts : Parts ({w,a,u,h,z,y} : Finset G) {z,a,u} {w} {h,y} := by
  have stock := R0.mixed_parts.flip
  rw [insert_comm h z] at stock
  have pr := (stock.back (by simp [(R0.hz_ne R0.zt).symm,R0.zy])).swap.flip
  rwa [insert_comm z h] at pr

theorem Switch.n_out (turn : R0.Switch V ρ d) (prot : R0.Protection)
    (noA : ∀ r, InsideY v O t m r → value v r {a,u} ≤ value v r (O r))
    (hz : ∀ r, OffThree p t m r → value v r {h,z} ≤ value v r (V r)) (os : OffThree p t m s) :
    Heads v s {z,a,u} (value v s (V s)) :=
  R0.n_guard ((R0.nomix_all prot noA os R0.ap).trans (turn.rise s)) (hz s os)

theorem Switch.n_budget (turn : R0.Switch V ρ d) (prot : R0.Protection)
    (noA : ∀ r, InsideY v O t m r → value v r {a,u} ≤ value v r (O r))
    (hz : ∀ r, OffThree p t m r → value v r {h,z} ≤ value v r (V r)) :
    v p h ≤ max (value v p {z,a,u}) (value v p {b,x,g}) := by
  apply le_of_not_gt
  intro bad
  have high : v p h ≤ value v p {h,y} := atom_le R0.trial.nn p (by simp)
  have cheap := bad.le.trans high
  have tg := R0.t_bound.le.trans (R0.nomix_t prot noA)
  have mono : value v t {a,u} ≤ value v t {z,a,u} := mono_value R0.trial.nn t (subset_insert ..)
  have bare (r : I) (H : Finset G) : Heads v r {w} (value v r H) :=
    bare_heads (sum_nonneg (fun _ _ => R0.trial.nn r _))
  have pay (r) := R0.at_high R0.highest.label (R0.tc R0.yt) r
  have rack := Switch.z_rack R0 turn
  apply R0.trial.no
  refine rack.finish R0.trial.nn {h,y} {w} {z,a,u} R0.n_parts.reverse
    ⟨high,heads_of_ge R0.trial.nn ((le_max_right _ _).trans cheap)⟩ ?_
    ((R0.j_pay_at t).mono (tg.trans mono))
    ⟨bare _ _,heads_of_ge R0.trial.nn ((le_max_left _ _).trans cheap)⟩ ?_
    ⟨Heads.raise (pay t) ((R0.setup.cap t).trans (tg.trans mono)),bare _ _⟩ ?_
  · rw [show value v m {w} = v m w by simp [value]];exact R0.j_pay_m
  · rw [show value v m {w} = v m w by simp [value]]
    exact ⟨Heads.raise (pay m) R0.mh,R0.n_at_m⟩
  exact fun r ro rt => ⟨Heads.raise (pay r) (rack.paid r ro rt).1,bare r _,
    Switch.n_out R0 turn prot noA hz ⟨ro,rt⟩⟩

theorem Switch.n_terminal (turn : R0.Switch V ρ d) (prot : R0.Protection)
    (noA : ∀ r, InsideY v O t m r → value v r {a,u} ≤ value v r (O r))
    (hz : ∀ r, OffThree p t m r → value v r {h,z} ≤ value v r (V r))
    (rack : ThreeRack v h {b,x,g} p t m U W)
    (same : ∀ r, InX v O p t r → W r = V r)
    (more : ∀ r, OffThree p t m r → value v r (V r) ≤ value v r (W r))
    (part : Parts U {z,a,u} {w} T)
    (reg : Regular v (fun i => v i h) {b,x,g} T)
    (gain : value v t {a,u} ≤ value v t T) : False := by
  have tz := (R0.nomix_t prot noA).trans gain
  exact Switch.terminal R0 turn rack same part reg (R0.t_bound.le.trans tz)
    (R0.n_guard gain tz) R0.n_at_m
    (fun r ro => Heads.raise (Switch.n_out R0 turn prot noA hz ro) (more r ro))
    (insert_subset (R0.tc R0.zt) R0.j_stock.core_middle)
    (.inl (by simp [insert_subset_iff])) (Switch.n_budget R0 turn prot noA hz)

end Rivals
#print axioms Rivals.Switch.n_budget
#print axioms Rivals.Switch.n_terminal
end
end EFXNPlusFive.CommonTopMenu
