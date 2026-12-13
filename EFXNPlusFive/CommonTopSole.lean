import EFXNPlusFive.CommonTopExterior

/-! [1379] A strict mixed request only at the old pair row. Choose its more valuable arm; independently price the largest deletion at m. -/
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


structure Sole (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g a b : G) : Prop
    extends Calm v C rank O p t m h u g where
  only : ∀ i, i ≠ p → ∀ c ∈ O p, value v i {c,u} ≤ value v i (O i)
  pp : O p = {a,b}
  ab : a ≠ b
  cheap : v p b ≤ v p a
  buy : value v p (O p) < value v p {a,u}

theorem TwoLow.dearest (L : TwoLow v C rank O p t m h u g)
    (paid_g : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (only : ∀ i, i ≠ p → ∀ c ∈ O p, value v i {c,u} ≤ value v i (O i)) :
    ∃ a b, Sole v C rank O p t m h u g a b := by
  obtain ⟨x,xp,i,strict⟩ := L.mixed_demand
  have ip : i = p := by_contra (fun ne => (only i ne x xp).not_gt strict)
  subst i
  obtain ⟨y,xy,pp⟩ := split_pair L.pair xp
  have F : Calm v C rank O p t m h u g := ⟨L,paid_g⟩
  rcases le_total (v p y) (v p x) with cheap|cheap
  · exact ⟨x,y,F,only,pp,xy,cheap,strict⟩
  refine ⟨y,x,F,only,pp.trans (pair_comm ..),xy.symm,cheap,strict.trans_le ?_⟩
  have yp : y ∈ O p := by rw [pp];simp
  rw [pair_price v p (F.distinct_pu xp),pair_price v p (F.distinct_pu yp)]
  exact add_le_add cheap le_rfl

namespace Sole
variable (F : Sole v C rank O p t m h u g a b)
include F

theorem ap : a ∈ O p := by rw [F.pp];simp
theorem bp : b ∈ O p := by rw [F.pp];simp
theorem au : a ≠ u := F.distinct_pu F.ap
theorem bu : b ≠ u := F.distinct_pu F.bp
theorem ha : h ≠ a := fun e =>
  (distinct F.paid).2.1 (F.paid.unique _ _ _ F.ap (e ▸ F.at_m))
theorem hb : h ≠ b := fun e =>
  (distinct F.paid).2.1 (F.paid.unique _ _ _ F.bp (e ▸ F.at_m))
theorem Ecard : (insert u (O p)).card = 3 := by
  rw [card_insert_of_notMem (show u ∉ O p from fun hu => F.distinct_pu hu rfl),F.pair]

theorem top_p : Heads v p (insert u (O p)) (value v p {a,u}) := by
  apply pad_heads F.trial.nn F.pair F.buy.le
  intro x xp
  rw [F.pp,mem_insert,mem_singleton] at xp
  rcases xp with e|e
  · rw [e]
  rw [e,pair_price v p F.bu,pair_price v p F.au]
  exact add_le_add F.cheap le_rfl

theorem oldE (ne : i ≠ p) : Heads v i (insert u (O p)) (value v i (O i)) :=
  pad_heads F.trial.nn F.pair (F.psource i) (F.only i ne)

theorem top_m : ∃ x ∈ insert u (O p),
    max (value v m (O t)) (value v m {h,g}) < value v m ((insert u (O p)).erase x) ∧
    Heads v m (insert u (O p)) (value v m ((insert u (O p)).erase x)) := by
  let E := insert u (O p)
  obtain ⟨x,hx,best⟩ := exists_max_image E (fun x => value v m (E.erase x))
    ⟨u,mem_insert_self ..⟩
  refine ⟨_,hx,?_,best⟩
  by_contra! cap
  have pay : Heads v m E (max (value v m (O t)) (value v m {h,g})) :=
    Heads.raise best cap
  have desire := F.buy.trans_le (mono_value F.trial.nn p
    (show ({a,u} : Finset G) ⊆ E from insert_subset (mem_insert_of_mem F.ap)
      (singleton_subset_iff.mpr (mem_insert_self ..))))
  obtain ⟨ρ,fp,top,rise⟩ := F.right_menu F.outside desire (Subset.refl _)
  apply F.trial.no
  apply board_finish F.trial.nn F.paid F.E_parts ρ
  intro j
  by_cases jm : j = m
  · subst j;rw [top]
    exact ⟨pay,covered F.trial.nn (le_max_left ..),covered F.trial.nn (le_max_right ..)⟩
  have up := (rise j jm).elim (fun e => e.2) (fun e => e.le)
  refine ⟨?_,Heads.raise (F.paid.efx j t) up,Heads.raise (F.pair_guarded F.h_core F.spare.mem j) up⟩
  by_cases jp : j = p
  · rw [jp,fp];simp only [board,↓reduceIte];exact covered F.trial.nn le_rfl
  exact Heads.raise (F.oldE jp) up

end Sole

#print axioms TwoLow.dearest
#print axioms Sole.top_m

end
end EFXNPlusFive.CommonTopMenu
