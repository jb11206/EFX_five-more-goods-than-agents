import EFXNPlusFive.CommonTopLeft

/-! [980] The p-origin alternate. The original p path is allowed to
traverse m: the old M pair then moves intact to a new holder. -/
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


abbrev Ticket (O : I → Finset G) (t : I) (g z : G) : Finset G :=
  insert g ((O t).erase z)

structure PStart (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g z a b : G) : Prop
    extends TwoLow v C rank O p t m h u g where
  outside : ¬ Home v O t m
  mixed : ∀ i x, x ∈ O p → value v i {x,u} ≤ value v i (O i)
  pp : O p = {a,b}
  ab : a ≠ b
  want : Wants v O t {a,g}
  zt : z ∈ O t
  strict : ∃ i, value v i (O i) < value v i (Ticket O t g z)

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem first_p (off : ¬ Home v O t m)
    (mixed : ∀ i x, x ∈ O p → value v i {x,u} ≤ value v i (O i))
    (zt : z ∈ O t) (bid : value v k (O k) < value v k (Ticket O t g z))
    (path : Walk (Arrow v O) p k) :
    ∃ a b A σ, PStart v C rank O p t m h u g z a b ∧
      Pose v O p t m (Ticket O t g z) (O m) A σ := by
  obtain ⟨a,ap,i,ti,_,_,ag,_⟩ := L.layout.low_sources.2.2
  obtain ⟨b,ab,pp⟩ := split_pair L.pair ap
  have ok := (L.alternate_prices mixed zt bid).1
  obtain ⟨A,act⟩ := give L.original.clear (old_path path ok) ok bid
  obtain ⟨σ,frame⟩ := L.original.shift_left rfl act
  exact ⟨a,b,A,σ,⟨L,off,mixed,pp,ab,⟨i,ti,ag⟩,zt,k,bid⟩,frame⟩

theorem path_for_alt (zt : z ∈ O t)
    (mixed : ∀ i x, x ∈ O p → value v i {x,u} ≤ value v i (O i))
    (bid : value v k (O k) < value v k (Ticket O t g z)) :
    Walk (Arrow v O) p k := by
  obtain ⟨r,src,path⟩ := L.trial.origin k
  have loc := L.trial.source_active src
  simp only [mem_insert,mem_singleton] at loc
  rcases loc with eq|eq|eq
  · exact eq ▸ path
  · exact ((L.alternate_prices mixed zt bid).1 (eq ▸ path)).elim
  exact (L.m_excluded (eq ▸ src) zt bid (eq ▸ path)).elim

end TwoLow

namespace PStart
variable (F : PStart v C rank O p t m h u g z a b)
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

theorem mhome : HomeGuard v O t (O m) := fun _ path =>
  le_of_not_gt (fun e => F.outside (path.tail e))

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

theorem owner (adv : Advance v O A) (eq : A i = Ticket O t g z) :
    value v i (O i) < value v i (Ticket O t g z) := by
  rcases adv i with e|e
  · exact (F.toTwoLow.spare.free i (by rw [← e,eq];simp [Ticket])).elim
  rwa [eq] at e

theorem mz (ha : x ∈ O p) (D : Pose v O p t m (Ticket O t g z) (O m) A σ) :
    HomeGuard v O t {x,z} := by
  have sub : ({x,z} : Finset G) ⊆ insert z (O p) :=
    insert_subset (mem_insert_of_mem ha) (singleton_subset_iff.mpr (by simp))
  exact D.house F.trial.toSelected
    (F.parts.into (by rw [F.dc_three];decide) (card_pair (F.pt_ne ha F.zt)).ge F.mc_two.ge sub)
    F.guard (F.toTwoLow.pair_guarded (F.pc ha) F.zc) (fun i => F.paid.efx i m)

end PStart

#print axioms TwoLow.first_p
#print axioms TwoLow.path_for_alt
#print axioms PStart.mz

end
end EFXNPlusFive.CommonTopMenu
