import EFXNPlusFive.CommonTopPLaunch

/-! [995] The price flip and first guard on b. Nothing here assumes
that the intact M pair is globally paid: only its original t cone
must pay it while its holder can change along an away path. -/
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


structure Flip (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g z a b : G) : Prop
    extends PStart v C rank O p t m h u g z a b where
  bz : v t b ≤ v t z
  top : max (value v t {h,z}) (value v t (Ticket O t g z)) < value v t {a,u}

namespace PStart
variable (F : PStart v C rank O p t m h u g z a b)
include F

theorem bg : b ≠ g := fun e => F.toTwoLow.spare.free p (e ▸ F.bp)
theorem ag : a ≠ g := fun e => F.toTwoLow.spare.free p (e ▸ F.ap)
theorem ug : u ≠ g := fun e => F.toTwoLow.spare.free m (e ▸ F.toTwoLow.at_u)
theorem bu : b ≠ u := F.au F.bp

theorem not_b : b ∉ O t := fun h' => F.pt_ne F.bp h' rfl
theorem not_a : a ∉ O t := fun h' => F.pt_ne F.ap h' rfl

theorem oldM : value v t {h,u} ≤ value v t (O t) := by
  rw [← F.topPair];exact F.mhome _ .refl

theorem gcheap (hx : x ∈ O t) : v t g ≤ v t x :=
  (F.toTwoLow.spare_prices (F.toTwoLow.first_cut F.mixed).2.2).1 _ hx

theorem gz : v t g ≤ v t z := F.gcheap F.zt

theorem old_t : value v t (O t) = v t z + value v t ((O t).erase z) := by
  simpa only [value,insert_erase F.zt] using
    (sum_insert (notMem_erase z (O t)) (f := v t))

theorem new_t : value v t (Ticket O t g z) = v t g + value v t ((O t).erase z) := by
  simp only [Ticket,value,sum_insert (show g ∉ (O t).erase z from
    fun e => F.toTwoLow.spare.free t (mem_erase.mp e).2)]

theorem outside_hg (off : ¬ Home v O t i) :
    value v i {h,g} ≤ value v i (O i) := by
  rcases F.toTwoLow.origins i with pi|ti|mi
  · exact (F.toTwoLow.first_cut F.mixed).1 i pi
  · exact (off ti).elim
  exact F.toTwoLow.shut_m i mi

theorem bg_paid (D : Pose v O p t m P H A σ) (S : Parts C P Q H)
    (pp : P.card = 2) (hh : H.card = 2) (bq : b ∈ Q) (gq : g ∈ Q) :
    Whole v A {b,g} := by
  have L := F.toTwoLow
  have guard := L.pair_guarded (F.pc F.bp) L.spare.mem
  have sub : ({b,g} : Finset G) ⊆ Q := insert_subset bq (singleton_subset_iff.mpr gq)
  have home := D.current_home F.trial.toSelected
    (S.into pp.ge (card_pair F.bg).ge hh.ge sub)
    (L.simple_bill D S pp hh (guard_up guard D.rise))
  intro i
  by_cases hi : Home v O t i
  · exact home.at_home D.home i hi
  exact (major_pair F.trial.nn L.hg (F.highest.best i b (F.pc F.bp))).trans
    ((F.outside_hg hi).trans (D.rise i))

theorem flip_bound (small : v t b ≤ v t z) (cap : x ∈ C) (xb : x ≠ b) :
    value v t {x,b} ≤ value v t {h,z} := by
  rw [pair_price v t xb,pair_price v t (F.toTwoLow.not_top F.zt)]
  exact add_le_add (F.highest.best t x cap) small

theorem first_bank (D : PLaunch v O p t m h u g z a b A σ) :
    Whole v A (insert b ((O t).erase z)) := by
  have L := F.toTwoLow
  have S := F.remaining F.ab F.pp
  have four : (insert b (Ticket O t g z)).card ≤ 4 := by
    rw [card_insert_of_notMem (show b ∉ Ticket O t g z by
      simp [Ticket,F.bg,F.not_b]),F.dc_three]
  have sub : (O t).erase z ⊆ insert b (Ticket O t g z) :=
    (subset_insert _ _).trans (subset_insert ..)
  have two : ((O t).erase z).card = 2 := by rw [card_erase_of_mem F.zt,F.triple]
  have pay := L.anchored D.state S (card_pair (F.pt_ne F.ap F.zt)) F.mc_two
    (by simp) L.at_m (by simp [Ticket]) F.want (.inr ⟨_,sub,two,F.vhigh.le⟩) four
  rw [erase_insert_of_ne F.bg,erase_insert (show g ∉ (O t).erase z from
    fun e => L.spare.free t (mem_erase.mp e).2)] at pay
  exact pay

theorem all_b (D : PLaunch v O p t m h u g z a b A σ)
    (xt : x ∈ O t) : Whole v A {b,x} := by
  by_cases e : x = z
  · rw [e];exact D.pair
  exact (F.first_bank D).restrict F.trial.nn
    (insert_subset (by simp) (singleton_subset_iff.mpr (by simp [e,xt])))

theorem flip (D : PLaunch v O p t m h u g z a b A σ) :
    Flip v C rank O p t m h u g z a b := by
  have mark := F.first_bank D t
  rw [D.state.home t (.refl : Home v O t t),F.old_t] at mark
  have bill : value v t (insert b ((O t).erase z)) = v t b + value v t ((O t).erase z) := by
    simp only [value,sum_insert (show b ∉ (O t).erase z by simp [F.not_b])]
  rw [bill] at mark
  have small := le_of_add_le_add_right mark
  refine ⟨F,small,?_⟩
  obtain ⟨y,hy,high⟩ := D.expensive
  have ua := (F.au F.ap).symm
  have ub := F.bu.symm
  rw [F.pp,mem_insert,mem_insert,mem_singleton] at hy
  rw [F.pp] at high
  have price := (le_max_left _ _).trans_lt high
  rcases hy with e|e|e
  · rw [e,erase_insert (show u ∉ ({a,b} : Finset G) by simp [ua,ub])] at price
    exact ((F.flip_bound small (F.pc F.ap) F.ab).not_gt price).elim
  · rw [e,erase_insert_of_ne ua,erase_insert (show a ∉ ({b} : Finset G) by simp [F.ab])] at price
    exact ((F.flip_bound small F.uc ub).not_gt price).elim
  rw [e,erase_insert_of_ne ub,erase_insert_of_ne F.ab,erase_singleton,
    insert_empty_eq,pair_comm u a] at high
  exact high

end PStart

#print axioms PStart.bg_paid
#print axioms PStart.all_b
#print axioms PStart.flip

end
end EFXNPlusFive.CommonTopMenu
