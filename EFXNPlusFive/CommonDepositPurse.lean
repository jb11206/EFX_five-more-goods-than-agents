import EFXNPlusFive.CommonDepositBank
import EFXNPlusFive.CommonRivalData
import EFXNPlusFive.CommonBPost

/-! [1231] §1. The private exterior receipt at m pays all three physical heads of the enlarged low pair. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

variable {ρ : Equiv.Perm I} {l : I} {f n : G} {M K T : Finset G}

namespace Deposit
variable (D : Deposit v C rank O p t m h u g a b k z w A σ)
include D

theorem pair_bank (initial : Wants v O t {a,g}) : PairBank v O t b g :=
  fun i _ hr _ hs => D.f_pair initial hr hs i

theorem t_bound : value v t (O t) < value v t {h,z} := by
  have gt := (D.low D.zt D.pose (show Home v O t t from .refl)).1
  apply lt_of_le_of_lt (mono_value D.trial.nn t (subset_insert g (O t)))
  rw [D.price_pool D.zt, pair_price _ _ (D.hz_ne D.zt),add_comm]
  exact add_lt_add_left gt _

theorem m_bound : Heads v m (Alt O t g z) (v m h) :=
  heads_of_ge D.trial.nn (D.low D.zt D.pose D.inside).1.le

theorem p_bound : Heads v p (Alt O t g z) (v p h) :=
  heads_of_ge D.trial.nn (D.p_alt z).le

theorem centre (cover : ∀ l ∈ insert w (insert u (O p)), l ∈ P ∨ l ∈ M)
    (size : P.card + M.card ≤ 4)
    (pp : v p h ≤ value v p P) (mm : v m h ≤ value v m M)
    (atp : Heads v p M (value v p P)) (atm : Heads v m P (value v m M))
    (att : Heads v t M (value v t {h,z}) ∧ Heads v t P (value v t {h,z}))
    (rest : ∀ i, i ∉ ({p,t,m} : Finset I) →
      Heads v i M (value v i (A i)) ∧ Heads v i P (value v i (A i))) : False := by
  have cov (l : G) (hl : l ∈ insert w C) :
      l ∈ Alt O t g z ∨ l ∈ ({h,z} : Finset G) ∨ l ∈ M ∨ l ∈ P := by
    by_cases main : l ∈ insert w (insert u (O p))
    · exact .inr (.inr (cover _ main).symm)
    have hc := (mem_insert.mp hl).resolve_left (fun e => main (by simp [e]))
    have old := ((D.spent D.zt).cover l).mp hc
    simp only [D.pp,mem_insert,mem_singleton] at main old ⊢
    tauto
  have small : (Alt O t g z).card + ({h,z} : Finset G).card + M.card + P.card ≤ 9 := by
    rw [D.alt_three D.zt,card_pair (D.hz_ne D.zt)]
    omega
  let Y := board (swapIn O (σ p) P) p t m (Alt O t g z) {h,z} M ∘ σ
  obtain ⟨pt,pm,tm⟩ := distinct D.paid
  have at_p : Y p = P := by
    have out := D.away_slot
    simp only [mem_insert,mem_singleton,not_or] at out
    simp [Y,board,out.1,out.2.1,out.2.2,swapIn]
  have at_t : Y t = {h,z} := by simp [Y,board,D.pose.frozen.hole,pt.symm]
  have at_m : Y m = M := by simp [Y,board,D.pose.frozen _ D.inside,pm.symm,tm.symm]
  have other (i) (hi : i ∉ ({p,t,m} : Finset I)) : Y i = A i := by
    simp only [mem_insert,mem_singleton,not_or] at hi
    have it : σ i ≠ t := fun e => hi.2.1 (σ.injective (e.trans D.pose.frozen.hole.symm))
    have im : σ i ≠ m := fun e => hi.2.2 (σ.injective (e.trans (D.pose.frozen _ D.inside).symm))
    by_cases ip : σ i = p
    · simp [Y,board,ip,D.pose.left ip]
    simp [Y,board,ip,it,im,swapIn,hi.1,D.pose.aside ip im]
  apply Swing.close4 D.trial D.away_slot D.original cov small σ
  intro i
  change Heads v i (Alt O t g z) (value v i (Y i)) ∧ Heads v i {h,z} (value v i (Y i)) ∧
    Heads v i M (value v i (Y i)) ∧ Heads v i P (value v i (Y i))
  have bill := D.at_high D.toTwoLow.h_core (D.tc D.zt)
  by_cases tri : i ∈ ({p,t,m} : Finset I)
  · simp only [mem_insert,mem_singleton] at tri
    rcases tri with eq|eq|eq
    · subst i; rw [at_p];exact ⟨Heads.raise D.p_bound pp,Heads.raise (bill p) pp,atp,self_heads D.trial.nn p _⟩
    · subst i; rw [at_t];exact ⟨Heads.raise (D.alt_heads D.zt t) D.t_bound.le,self_heads D.trial.nn t _,att⟩
    · subst i; rw [at_m];exact ⟨Heads.raise D.m_bound mm,Heads.raise (bill m) mm,self_heads D.trial.nn m _,atm⟩
  rw [other i tri]
  exact ⟨Heads.raise (D.alt_heads D.zt i) (D.pose.rise i),Heads.raise (bill i)
    ((D.setup.cap i).trans (D.pose.rise i)),rest i tri⟩

theorem m_E : Heads v m (insert u (O p)) (v m w) := by
  intro x hx
  let J := (insert u (O p)).erase x
  have xc := (insert_subset D.uc (D.paid.active p (by simp)).2) hx
  have uc : u ∉ O p := fun hu => D.distinct_pu hu rfl
  have size : J.card = 2 := by
    unfold J; rw [card_erase_of_mem hx,card_insert_of_notMem uc,D.pair]
  have sub : J ⊆ C := (erase_subset ..).trans (insert_subset D.uc (D.paid.active p (by simp)).2)
  have pair (i : I) : Heads v i J (v i h) := high_pair D.trial.nn D.highest sub size i
  have old (i : I) (ip : i ≠ p) : Heads v i J (value v i (O i)) ∧ Heads v i {w,x} (value v i (O i)) :=
    ⟨Heads.raise (pair i) (D.setup.cap i),pair_heads D.trial.nn (D.quiet i ip) (D.paid.paid i x xc)⟩
  apply le_of_not_gt
  intro bid
  have mp := D.mh.trans bid.le
  have pp := (D.setup.cap p).trans (D.price.le.trans (atom_le D.trial.nn p (mem_insert_self w {x})))
  apply D.centre (P := {w,x}) (M := J) _ _ pp mp (Heads.raise (pair p) pp)
    (pair_heads D.trial.nn bid.le ((D.highest.best m x xc).trans mp))
  · obtain ⟨hi,hj⟩ := old t (distinct D.paid).1.symm
    exact ⟨Heads.raise hi D.t_bound.le,Heads.raise hj D.t_bound.le⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := old i (fun eq => hi (by simp [eq]))
    exact ⟨Heads.raise h₁ (D.pose.rise i),Heads.raise h₂ (D.pose.rise i)⟩
  · intro l hl
    by_cases xl : l = x
    · exact .inl (by simp [xl])
    rcases mem_insert.mp hl with eq|eq
    · exact .inl (by simp [eq])
    exact .inr (mem_erase.mpr ⟨xl,eq⟩)
  · rw [size]
    have n := card_insert_le w ({x} : Finset G)
    rw [card_singleton] at n
    omega

end Deposit
#print axioms Deposit.m_E
#print axioms Deposit.centre
end
end EFXNPlusFive.CommonTopMenu
