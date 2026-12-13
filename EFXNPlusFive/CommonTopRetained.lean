import EFXNPlusFive.CommonTopOutside

/-! [1021] Keeping the old top pair inside the frozen region excludes every failed terminal search with an independently funded ticket. -/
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


omit [Fintype I] [Fintype G] in
theorem Defect.not_fixed (D : Defect v A t X) (nn : ∀ i x, 0 ≤ v i x)
    (old : ∀ i j, j ≠ t → Heads v i (A j) (value v i (O i)))
    (fixed : ∀ j, Home v O t j → j ≠ t → A j = O j)
    (path : Home v O t k) (kt : k ≠ t) (here : k ∈ X) : False := by
  unfold Home at path
  induction path with
  | refl => exact kt rfl
  | @tail i j before edge ih =>
    have pay : value v i (O i) ≤ value v i (A j) := by
      rw [fixed _ (before.tail edge) kt]
      exact le_of_lt edge
    have back := mem_erase.mp (D.pull nn here (fun l hl =>
      Heads.raise (old i l (fun eq => hl (eq ▸ D.pool))) pay))
    exact ih back.1 back.2

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem no_M_origin (D : Pose v O p t m P H A σ) (off : ¬ Home v O t s) : σ s ≠ m :=
  fun eq => D.frozen.out off (eq ▸ L.inside)

theorem mc_two : (O m).card = 2 := by rw [L.topPair,card_pair L.hu]

theorem m_bill (i : I) : Heads v i (O m) (v i h) :=
  L.atom_pair (L.paid.active m (by simp)).2 L.mc_two i

theorem retained_trident (fixed : Still v O t A) (Z : Terminal v (Function.update A t J) t)
    (K : Trident C (Function.update A t J) t d₀ e r P (O m) Q)
    (old : ∀ i j, j ≠ t → Heads v i ((Function.update A t J) j) (value v i (O i)))
    (high : v t h ≤ value v t P)
    (atom : r ≠ t → Heads v t Q (value v t P)) : False := by
  obtain ⟨X,D⟩ := Z.defect L.trial.no
  have keep (j) (jh : Home v O t j) (jt : j ≠ t) :
      Function.update A t J j = O j := by rw [Function.update_of_ne jt,fixed j jh]
  have mt := (distinct L.paid).2.2.symm
  have em := Z.unique e m h (by rw [K.middle];exact L.at_m)
    (by rw [keep _ L.inside mt];exact L.at_m)
  have price (j) (jt : j ≠ t) :
      Heads v t (Function.update A t J j) (value v t (Function.update A t J d₀)) := by
    rw [K.left]
    by_cases jd : j = d₀
    · rw [jd,K.left];exact covered L.trial.nn le_rfl
    by_cases je : j = e
    · rw [je,K.middle];exact Heads.raise (L.m_bill _) high
    by_cases jr : j = r
    · subst j;rw [K.right];exact atom jt
    obtain ⟨q,_,eq⟩ := K.other _ jt jd je jr
    rw [eq];exact bare_heads ((L.trial.nn t h).trans high)
  have reached := (L.two_exits Z D old K.core price).1
  exact D.not_fixed L.trial.nn old keep L.inside mt (em ▸ reached)

end TwoLow

structure InnerStart (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g z a b : G) : Prop
    extends TwoLow v C rank O p t m h u g where
  mixed : ∀ i x, x ∈ O p → value v i {x,u} ≤ value v i (O i)
  pp : O p = {a,b}
  ab : a ≠ b
  want : Wants v O t {a,g}
  zt : z ∈ O t
  strict : ∃ i, value v i (O i) < value v i (Ticket O t g z)

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem first_inside
    (mixed : ∀ i x, x ∈ O p → value v i {x,u} ≤ value v i (O i))
    (zt : z ∈ O t) (bid : value v k (O k) < value v k (Ticket O t g z))
    (path : Walk (Arrow v O) p k) :
    ∃ a b A σ, InnerStart v C rank O p t m h u g z a b ∧
      Pose v O p t m (Ticket O t g z) (O m) A σ := by
  obtain ⟨a,ap,i,ti,_,_,ag,_⟩ := L.layout.low_sources.2.2
  obtain ⟨b,ab,pp⟩ := split_pair L.pair ap
  have ok := (L.alternate_prices mixed zt bid).1
  obtain ⟨A,act⟩ := give L.original.clear (old_path path ok) ok bid
  obtain ⟨σ,frame⟩ := L.original.shift_left rfl act
  exact ⟨a,b,A,σ,⟨L,mixed,pp,ab,⟨i,ti,ag⟩,zt,k,bid⟩,frame⟩

end TwoLow

namespace InnerStart
variable (F : InnerStart v C rank O p t m h u g z a b)
include F

theorem ap : a ∈ O p := by rw [F.pp];simp
theorem bp : b ∈ O p := by rw [F.pp];simp
theorem pc (ha : x ∈ O p) : x ∈ C := (F.paid.active p (by simp)).2 ha
theorem tc (ht : x ∈ O t) : x ∈ C := (F.paid.active t (by simp)).2 ht
theorem zc : z ∈ C := F.tc F.zt
theorem mc (hm : x ∈ O m) : x ∈ C := (F.paid.active m (by simp)).2 hm
theorem uc : u ∈ C := F.mc F.toTwoLow.at_u

theorem pt_ne (ha : x ∈ O p) (hy : y ∈ O t) : x ≠ y :=
  fun eq => (distinct F.paid).1 (F.paid.unique _ _ _ ha (eq ▸ hy))

theorem au (ha : x ∈ O p) : x ≠ u :=
  fun eq => (distinct F.paid).2.1 (F.paid.unique _ _ _ ha (eq ▸ F.toTwoLow.at_u))

theorem tu (ht : x ∈ O t) : x ≠ u :=
  fun eq => F.toTwoLow.off_u (eq ▸ ht)

theorem tg (ht : x ∈ O t) : x ≠ g :=
  fun eq => F.toTwoLow.spare.free t (eq ▸ ht)

theorem mc_two : (O m).card = 2 := by rw [F.topPair,card_pair F.toTwoLow.hu]

theorem dc_three : (Ticket O t g z).card = 3 := by
  unfold Ticket
  rw [card_insert_of_notMem (show g ∉ (O t).erase z from
    fun e => F.toTwoLow.spare.free t (mem_erase.mp e).2),card_erase_of_mem F.zt,F.triple]

theorem thome : HomeGuard v O t (Ticket O t g z) :=
  F.toTwoLow.alternate_shut (F.toTwoLow.first_cut F.mixed).2.2 F.zt

theorem guard : Early.Guarded v O (Ticket O t g z) :=
  F.toTwoLow.alternate_guard (F.toTwoLow.first_cut F.mixed).2.2 F.zt

theorem vhigh : v t h < value v t ((O t).erase z) := by
  obtain ⟨k,bid⟩ := F.strict
  exact F.toTwoLow.any_t_price F.mixed F.zt bid

theorem thigh : v t h ≤ value v t (Ticket O t g z) :=
  F.vhigh.le.trans (mono_value F.trial.nn _ (subset_insert ..))

theorem parts : Parts C (Ticket O t g z) (insert z (O p)) (O m) :=
  ((F.toTwoLow.alternate_parts F.zt).back
    (fun e => (distinct F.paid).2.2 (F.paid.unique _ _ _ F.zt e))).reverse

theorem mz (ha : x ∈ O p) (D : Pose v O p t m (Ticket O t g z) (O m) A σ) :
    HomeGuard v O t {x,z} := by
  have sub : ({x,z} : Finset G) ⊆ insert z (O p) :=
    insert_subset (mem_insert_of_mem ha) (singleton_subset_iff.mpr (by simp))
  exact D.house F.trial.toSelected
    (F.parts.into (by rw [F.dc_three];decide) (card_pair (F.pt_ne ha F.zt)).ge F.mc_two.ge sub)
    F.guard (F.toTwoLow.pair_guarded (F.pc ha) F.zc) (fun i => F.paid.efx i m)

end InnerStart

#print axioms TwoLow.retained_trident
#print axioms TwoLow.first_inside
#print axioms InnerStart.mz

end
end EFXNPlusFive.CommonTopMenu
