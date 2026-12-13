import EFXNPlusFive.CommonTopSolePrice

/-! [1379] The two complementary central menus force a large proper T head and the full P+g bill. All heads are literal erasures. -/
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

namespace Sole
variable (F : Sole v C rank O p t m h u g a b)
include F

theorem central (xe : x ∈ insert u (O p)) :
    Parts C {h,x} (insert g (O t)) ((insert u (O p)).erase x) := by
  have S := F.E_parts.flip
  rw [pair_comm h g] at S
  have G := (S.release (show g ∉ ({h} : Finset G) by simp [F.hg.symm])).swap
  have W : Parts C (insert g (O t)) (insert x ((insert u (O p)).erase x)) {h} := by
    rw [insert_erase xe];exact G
  rw [pair_comm h x]
  exact (W.release (notMem_erase _ _)).swap

theorem front : Parts C {a,u} (insert g (O t)) {h,b} := by
  have eq : (insert u (O p)).erase b = ({a,u} : Finset G) := by
    rw [F.pp,erase_insert_of_ne F.bu.symm,erase_insert_of_ne F.ab,erase_singleton,
      insert_empty_eq,pair_comm u a]
  rw [← eq]
  exact (F.central (mem_insert_of_mem F.bp)).reverse

theorem prepare (S : Parts C P (insert g (O t)) H) (pp : P.card = 2) (hh : H.card = 2)
    (σ : Equiv.Perm I)
    (bill : ∀ i, Quota v O t g h i (value v i (board O p t m P (insert g (O t)) H (σ i)))) :
    False := by
  apply F.trial.no
  refine board_finish F.trial.nn F.paid S σ (fun i => ?_)
  exact ⟨Heads.raise (F.atom_pair S.swap.core_middle pp i) (bill i).1,
    (bill i).2,Heads.raise (F.atom_pair S.core_right hh i) (bill i).1⟩

theorem pool_quota (hi : v i h ≤ value v i (O t)) :
    Quota v O t g h i (value v i (insert g (O t))) :=
  ⟨hi.trans (mono_value F.trial.nn _ (subset_insert ..)),covered F.trial.nn le_rfl⟩

theorem central_block (S : Parts C P (insert g (O t)) H) (pp : P.card = 2)
    (hh : H.card = 2) (pbill : Quota v O t g h p (value v p P)) :
    ¬ Quota v O t g h m (value v m H) := by
  intro bill
  obtain ⟨pt,pm,tm⟩ := distinct F.paid
  apply F.prepare S pp hh (Equiv.refl _)
  intro i
  by_cases ip : i = p
  · simpa [ip,board] using pbill
  by_cases it : i = t
  · simpa [it,board,pt.symm] using F.pool_quota (F.setup.cap t)
  by_cases im : i = m
  · simpa [im,board,pm.symm,tm.symm] using bill
  simpa [board,ip,it,im] using F.quota_other ip

theorem m_dear : ∃ z ∈ O t, value v m {h,g} < value v m (Alt O t g z) ∧
    value v m {h,b} < value v m (Alt O t g z) := by
  obtain ⟨x,xe,high,_⟩ := F.top_m
  let K := (insert u (O p)).erase x
  have ksize : K.card = 2 := by unfold K;rw [card_erase_of_mem xe,F.Ecard]
  have hx : h ≠ x := fun eq => F.E_parts.ph x xe (by rw [← eq];simp)
  have notK := F.central_block (F.central xe) (card_pair hx) ksize (F.quota_H xe)
  have notB := F.central_block F.front (card_pair F.au) (card_pair F.hb) F.quota_A
  let W := max (value v m K) (value v m {h,b})
  have bad : ¬ Quota v O t g h m W := by
    unfold W
    rcases le_total (value v m K) (value v m {h,b}) with le|le
    · rw [max_eq_right le];exact notB
    rw [max_eq_left le];exact notK
  have top : value v m {h,g} ≤ W :=
    (le_max_right _ _).trans (high.le.trans (le_max_left ..))
  have T : value v m (O t) ≤ W :=
    (le_max_left _ _).trans (high.le.trans (le_max_left ..))
  have H := (atom_le F.trial.nn m (show h ∈ ({h,g} : Finset G) by simp)).trans top
  have miss : ¬ ∀ z ∈ O t, value v m (Alt O t g z) ≤ W :=
    fun hits => bad ((quota_iff (F.spare.free t)).mpr ⟨H,T,hits⟩)
  push Not at miss
  obtain ⟨z,zt,price⟩ := miss
  exact ⟨z,zt,top.trans_lt price,(le_max_right ..).trans_lt price⟩

theorem m_bill_T : v m h ≤ value v m (O t) ∧ Heads v m (insert g (O p)) (value v m (O t)) := by
  obtain ⟨z,_,dear,strong⟩ := F.m_dear
  have showD : value v m (Alt O t g z) = v m g + value v m ((O t).erase z) := by
    simp only [Alt,value,sum_insert (show g ∉ (O t).erase z from
      fun e => F.spare.free t (mem_erase.mp e).2)]
  rw [showD,pair_price v m F.hg] at dear
  have cut : v m h ≤ value v m ((O t).erase z) := by linarith only [dear]
  have rest := mono_value F.trial.nn m (erase_subset z (O t))
  have high := cut.trans rest
  have arms := fun x xp => F.arm_low F.paid_g F.inside high (a := x) xp
  refine ⟨high,pad_heads F.trial.nn F.pair ?_ (fun x xp => (arms x xp).le.trans high)⟩
  have compare := arms a F.ap
  have ag : a ≠ g := fun e => F.spare.free p (e ▸ F.ap)
  rw [pair_price v m ag] at compare
  rw [showD,pair_price v m F.hb] at strong
  rw [F.pp,pair_price v m F.ab]
  linarith only [strong,compare,rest]

end Sole

#print axioms Sole.m_dear
#print axioms Sole.m_bill_T

end
end EFXNPlusFive.CommonTopMenu
