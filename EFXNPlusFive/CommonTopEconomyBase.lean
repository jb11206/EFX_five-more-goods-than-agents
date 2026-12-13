import EFXNPlusFive.CommonTopInnerSweep
import EFXNPlusFive.CommonConeLow

/-! [1034,1063] Alternate prices with both g-arms paid, with no assumption at all about mixed requests in the old t cone. -/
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

open EFXNPlusFive.CommonReach
variable {R U V W : Finset G}

/-- A strict release by a bare seat is excluded by a high current
ticket or by an individually priced proper subset of the free pool. -/
def FundedAt (v : I → G → ℝ) (A : I → Finset G) (k : I) (h : G) (P Q : Finset G) : Prop :=
  v k h ≤ value v k P ∨
    ∃ J ⊂ Q, 2 ≤ J.card ∧ Early.Guarded v A J ∧ v k h ≤ value v k J

structure Calm (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g : G) : Prop
    extends TwoLow v C rank O p t m h u g where
  paid_g : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i)

namespace Calm
variable (S : Calm v C rank O p t m h u g)
include S

theorem inside : Home v O t m := S.toTwoLow.inside

theorem setup : Setup v C rank O p t m h := S.inside_setup S.inside

theorem outside : ¬ Home v O t p := fun tp =>
  (distinct S.paid).1.symm (S.psource.no_entry tp)

theorem origin (off : ¬ Home v O t i) : Home v O p i :=
  (S.origins i).resolve_right (fun h' => h'.elim off (fun mi => off (S.inside.trans mi)))

theorem pc (ha : a ∈ O p) : a ∈ C := (S.paid.active p (by simp)).2 ha
theorem tc (hz : z ∈ O t) : z ∈ C := (S.paid.active t (by simp)).2 hz
theorem uc : u ∈ C := (S.paid.active m (by simp)).2 S.toTwoLow.at_u
theorem distinct_pt (ha : a ∈ O p) (hz : z ∈ O t) : a ≠ z :=
  fun e => (distinct S.paid).1 (S.paid.unique p t z (e ▸ ha) hz)
theorem distinct_pu (ha : a ∈ O p) : a ≠ u :=
  fun e => (distinct S.paid).2.1 (S.paid.unique p m u (e ▸ ha) S.toTwoLow.at_u)
theorem distinct_tg (hz : z ∈ O t) : z ≠ g :=
  fun e => S.toTwoLow.spare.free t (e ▸ hz)

theorem parts (hz : z ∈ O t) :
    Parts C (Alt O t g z) (insert z (O p)) (O m) := by
  have nz : z ∉ O m := fun e => (distinct S.paid).2.2 (S.paid.unique _ _ _ hz e)
  exact ((S.alternate_parts hz).back nz).reverse

theorem alt_three (hz : z ∈ O t) : (Alt O t g z).card = 3 := by
  rw [Alt,card_insert_of_notMem (show g ∉ (O t).erase z from
    fun e => S.toTwoLow.spare.free t (mem_erase.mp e).2),card_erase_of_mem hz,S.triple]

theorem alt_heads (hz : z ∈ O t) : Early.Guarded v O (Alt O t g z) :=
  S.alternate_guard S.paid_g hz

theorem alt_home (hz : z ∈ O t) : HomeGuard v O t (Alt O t g z) :=
  S.alternate_shut S.paid_g hz

theorem place (hz : z ∈ O t) (bid : value v i (O i) < value v i (Alt O t g z)) :
    ∃ A σ, Pose v O p t m (Alt O t g z) (O m) A σ := by
  have away : ¬ Home v O t i := fun ti => (S.alt_home hz i ti).not_gt bid
  obtain ⟨A,act⟩ := give S.original.clear (old_path (S.origin away) away) away bid
  exact ⟨A,S.original.shift_left rfl act⟩

theorem t_arm (hz : z ∈ O t) (ha : a ∈ O p)
    (D : Pose v O p t m (Alt O t g z) (O m) A σ) : HomeGuard v O t {a,z} := by
  have sub : ({a,z} : Finset G) ⊆ insert z (O p) :=
    insert_subset (mem_insert_of_mem ha) (singleton_subset_iff.mpr (mem_insert_self _ _))
  have patch := (S.parts hz).into (by rw [S.alt_three hz];decide)
    (card_pair (S.distinct_pt ha hz)).ge S.setup.two.ge sub
  intro k tk
  rw [← D.home k tk]
  exact D.forbid_home_current S.trial.toSelected patch (guard_up (S.alt_heads hz) D.rise)
    (guard_up (S.pair_guarded (S.pc ha) (S.tc hz)) D.rise) (S.setup.guard_m D.rise) k tk

theorem opposite_arm (hz : z ∈ O t) (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (want : Wants v O t {a,g}) (D : Pose v O p t m (Alt O t g z) (O m) A σ) :
    Whole v O {b,z} := by
  obtain ⟨j,tj,bid⟩ := want
  intro i
  by_cases ti : Home v O t i
  · exact S.t_arm hz hb D i ti
  exact le_of_not_gt (fun req =>
    S.trial.no_crossed_arms (by simp) (by simp) (distinct S.paid).1 hb ha ab.symm hz
      S.toTwoLow.spare.mem (Or.inr S.toTwoLow.spare.free) (S.distinct_tg hz)
      (S.origin ti) tj ti req bid.le)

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

theorem seed (D : Pose v O p t m P (O m) A σ) (sub : P ⊆ Q) :
    ∃ j, ¬ Home v O t j ∧ value v j (O j) ≤ value v j Q := by
  let j := σ.symm p
  have jp : σ j = p := σ.apply_symm_apply p
  have low := D.rise j
  rw [D.left jp] at low
  exact ⟨j,fun tj => S.outside ((D.frozen j tj).symm.trans jp ▸ tj),
    low.trans (mono_value S.trial.nn j sub)⟩

theorem base : Parts C (insert g (O p)) (O t) (O m) := by
  have r : Parts (insert g (O m)) {g} ∅ (O m) := by
    refine ⟨fun y => by simp,fun y _ => notMem_empty _,?_,fun y hy => (notMem_empty y hy).elim⟩
    intro y hy
    rw [mem_singleton.mp hy]
    exact S.toTwoLow.spare.free m
  simpa using parts_of_old S.paid S.toTwoLow.spare r

theorem full (hz : z ∈ O t) (D : Pose v O p t m (Alt O t g z) (O m) A σ)
    (guard : Early.Guarded v A (insert z (O p))) :
    ∀ k, Home v O t k → value v k (Alt O t g z) < v k h ∧
      value v k (insert z (O p)) < v k h := by
  have up := mono_value S.trial.nn p (subset_insert z (O p))
  exact S.setup.full_low D (S.parts hz) (guard_up (S.alt_heads hz) D.rise) guard
    ⟨p,(S.setup.cap p).trans up,Heads.raise (S.alt_heads hz p) up⟩ (.inl (S.alt_heads hz))

theorem shut_p (hx : x ∈ O p) : Shut v O p {x,g} := by
  have ht : p ∈ ({p,t,m} : Finset I) := by simp
  have diff : x ≠ g := fun e => S.spare.free p (e ▸ hx)
  have sub : ({x,g} : Finset G) ⊆ insert g (O p) :=
    insert_subset (mem_insert_of_mem hx) (singleton_subset_iff.mpr (mem_insert_self _ _))
  have guard := pair_guard (insert_subset ((S.paid.active p ht).2 hx)
    (singleton_subset_iff.mpr S.spare.mem)) (card_pair diff) S.paid.paid
  exact fun _ path => S.trial.no_local ht S.spare.mem S.spare.free sub (card_pair diff).ge
    guard path

theorem active (D : Pose v O p t m P (O m) A σ) (part : Parts C P Q (O m))
    (pp : 2 ≤ P.card) (pg : Early.Guarded v O P)
    (tk : Home v O t k) (fund : FundedAt v A k h P Q)
    (sub : J ⊂ Q) (jc : 2 ≤ J.card) (guard : Early.Guarded v A J)
    (src : OuterSource v O t A s) (act : Slide v O t A B s J) : σ s = p := by
  by_contra np
  have U := S.setup
  obtain ⟨q,out,old⟩ := D.aside_mem S.paid src.1 np (S.toTwoLow.no_M_origin D src.1)
  obtain ⟨x,_,stock⟩ := U.choose_stock part pp sub jc
  have pay := guard_up pg D.rise
  have low : value v k P < v k h ∧ value v k J < v k h ∧ value v k {q,x} < v k h := by
    by_cases pair : P.card = 2
    · exact U.bare_new D stock src out old act pair guard k tk
    have size := parts_size part
    have short := card_lt_card sub
    rw [U.two,U.eight] at size
    exact U.bare_old D stock src out old act (by omega) pay (.inl pg) k tk
  rcases fund with hp|⟨Y,ys,yy,yg,high⟩
  · exact low.1.not_ge hp
  obtain ⟨_,_,alt⟩ := U.choose_stock part pp ys yy
  exact U.prepad D alt src out old pay yg tk high
    ((atom_le S.trial.nn k (show q ∈ ({q,x} : Finset G) by simp)).trans
      (low.2.2.le.trans high))
    (heads_of_ge S.trial.nn (low.1.le.trans high))

theorem not_full (D : Pose v O p t m P (O m) A σ) (part : Parts C P Q (O m))
    (pg : Early.Guarded v O P)
    (tk : Home v O t k) (fund : FundedAt v A k h P Q)
    (seed : ∃ i, v i h ≤ value v i Q ∧ Heads v i P (value v i Q)) :
    ¬ Early.Guarded v A Q := by
  intro qg
  obtain ⟨pl,ql⟩ := S.setup.full_low D part (guard_up pg D.rise) qg seed (.inl pg) k tk
  rcases fund with high|⟨J,sub,_,_,high⟩
  · exact pl.not_ge high
  exact ql.not_ge (high.trans (mono_value S.trial.nn _ sub.le))

end Calm

#print axioms Calm.active
#print axioms Calm.not_full

end
end EFXNPlusFive.CommonTopMenu
