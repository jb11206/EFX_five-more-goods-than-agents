import EFXNPlusFive.CommonTopRelay

/-! Both orientations of the relay are paid. The deferred M guard
is charged only after its release or when u is actually loose. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B N : I → Finset G} {Q J Y : Finset G} {q y w c d l : G} {s : I}
variable {d₀ d₁ : I} {X : Finset I}

variable {R N₀ N₁ : Finset G} {l₁ l₂ : G}

structure Joined (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (h g a x y c : G) (R : Finset G) (A B : I → Finset G) (τ : Equiv.Perm I) : Prop where
  state : Pose v O p t m {h,c} (Grab g R c) B τ
  gain : Advance v A B
  hx : Whole v B {h,x}
  ay : Whole v B {a,y}

namespace PStart
variable (F : PStart v C rank O p t m h u g z a b)
include F

theorem rotate (D : Pose v O p t m P J A σ) :
    Pose v O p t m J P A (σ.trans (Equiv.swap p m)) :=
  D.turn F.paid (fun tp => (distinct F.paid).1 (F.psource.no_entry tp).symm) F.outside

end PStart

namespace PFrame
variable (D : PFrame v O p t m h u g z a b x y R A σ)
include D

theorem high_relay (F : Flip v C rank O p t m h u g z a b) (hc : c ∈ R)
    (K : Award v O p t m g g (insert g R) (Grab g R c) A B σ s) (sm : σ s = m) :
    Relay v C O p t m h h x c {a,y} (Grab g R c) A B (σ.trans (Equiv.swap p m)) s := by
  have S := D.round F
  have hx := D.hhome.source D.state.home K.src (D.state.right F.paid sm)
  have upper := atom_le F.trial.nn t (show h ∈ ({h,x} : Finset G) by simp)
  have ch := (F.pads (D.fan.sub hc)).2.1
  have px : Whole v A {x,c} := by
    rw [pair_comm];exact fun i => (major_pair F.trial.nn (F.pads D.fan.xp).2.1
      (F.highest.best i c (F.pads (D.fan.sub hc)).1)).trans (hx i)
  refine ⟨F.rotate D.state,?_,(F.pads D.fan.xp).2.1,ch,D.grab_fresh F.toPStart hc,
    S.pcard,D.grab_three F.toPStart hc,K.guard,D.hhome,D.yhome,K.home,K.src,
    by simp [sm],K.step,px,?_,.inl upper⟩
  · rw [grab_pool hc];exact S.parts.reverse
  exact (upper.trans (mono_value F.trial.nn _ (subset_insert ..))).trans (le_max_left ..)

theorem low_relay (F : Flip v C rank O p t m h u g z a b) (hc : c ∈ R)
    (K : Award v O p t m g g (insert g R) (Grab g R c) A B σ s) (sp : σ s = p) :
    Relay v C O p t m h a y c {h,x} (Grab g R c) A B σ s := by
  have S := D.round F
  have ay := F.pt_ne F.ap D.fan.yt
  have ac := (F.pads (D.fan.sub hc)).2.2.1
  have pay : Whole v A {y,c} := by
    rcases mem_insert.mp (D.fan.sub hc) with cu|hc'
    · rw [cu]
      exact D.paid_u F.toPStart (F.tc D.fan.yt) (fun e => D.fan.out_x ((e.trans cu.symm) ▸ hc))
    exact F.team D.state.rise D.arm D.bg (by simp [D.fan.yt]) (by
      simp only [mem_insert] at hc' ⊢;tauto)
  refine ⟨D.state,?_,ay,ac,D.grab_fresh F.toPStart hc,S.hcard,D.grab_three F.toPStart hc,
    K.guard,D.yhome,D.hhome,K.home,K.src,sp,K.step,pay,?_,?_⟩
  · rw [grab_pool hc];exact S.parts
  · obtain ⟨l,_,cap⟩ := D.funding F
    have rest := mono_value F.trial.nn t (erase_subset l R)
    have price : value v t R = v t c + value v t (R.erase c) := by
      simpa only [value,insert_erase hc] using (sum_insert (notMem_erase c R) (f := v t))
    have body := mono_value F.trial.nn t (subset_insert g (R.erase c))
    have full : value v t (insert c {a,y}) = v t c + value v t {a,y} := by
      simp only [value,sum_insert (show c ∉ ({a,y} : Finset G)
        by simp [ac.symm,show c ≠ y from fun e => D.fan.out_y (e ▸ hc)])]
    apply le_of_not_gt
    intro short
    obtain ⟨one,two⟩ := max_lt_iff.mp short
    unfold Grab at two
    linarith only [one,two,full,body,price,rest,cap]
  rw [grab_pool hc];exact S.other

theorem new_low (F : PStart v C rank O p t m h u g z a b) (hc : c ∈ R)
    (bad : ¬ Whole v A {a,c}) : c ∈ O t := by
  rcases mem_insert.mp (D.fan.sub hc) with cu|hc'
  · apply False.elim;apply bad;rw [cu]
    exact fun i => (F.mixed i a F.ap).trans (D.state.rise i)
  rcases mem_insert.mp hc' with cb|ct
  · apply False.elim;apply bad;rw [cb,← F.pp]
    exact fun i => (F.psource i).trans (D.state.rise i)
  exact ct

theorem restore_h (F : PStart v C rank O p t m h u g z a b)
    (top : Peak v O p t m h u g z a b A)
    (hc : c ∈ R) (next : Pose v O p t m {a,y} {h,c} B τ)
    (home : HomeGuard v O t {h,c}) (seen : Seen v O (Grab g R c))
    (release : Whole v A {h,x})
    (rise : Rise v A B) (inc : ∃ i, value v i (A i) < value v i (B i)) : False := by
  apply top _ rise inc
  refine ⟨c,y,insert x (R.erase c),τ,next,D.fan.turn_h hc,D.yhome,home,?_,
    D.ticket.up rise,fun l hl => (D.arm l hl).up rise,D.bg.up rise,
    .inr ((D.released release).up rise)⟩
  rw [insert_comm]
  exact seen.up F.trial.nn (subset_insert ..)

theorem restore_a (F : PStart v C rank O p t m h u g z a b)
    (top : Peak v O p t m h u g z a b A)
    (hc : c ∈ R) (next : Pose v O p t m {a,c} {h,x} B τ)
    (home : HomeGuard v O t {a,c}) (seen : Seen v O (Grab g R c))
    (bad : ¬ Whole v A {a,c})
    (rise : Rise v A B) (inc : ∃ i, value v i (A i) < value v i (B i)) : False := by
  apply top _ rise inc
  refine ⟨x,c,insert y (R.erase c),τ,next,D.fan.turn_a hc (D.new_low F hc bad),home,
    D.hhome,?_,D.ticket.up rise,fun l hl => (D.arm l hl).up rise,D.bg.up rise,
    D.defer.imp_right (fun w => w.up rise)⟩
  rw [insert_comm]
  exact seen.up F.trial.nn (subset_insert ..)

end PFrame

#print axioms PFrame.high_relay
#print axioms PFrame.low_relay
#print axioms PFrame.restore_h
#print axioms PFrame.restore_a

end
end EFXNPlusFive.CommonTopMenu
