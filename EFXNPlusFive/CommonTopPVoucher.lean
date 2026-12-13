import EFXNPlusFive.CommonTopPTandem

/-! [980] Bare-source pricing. The detected D buyer can afford P
at the new heads and the discharged physical singleton q, even if
that would be a utility decrease from the current comparison. -/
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


structure Voucher (v : I → G → ℝ) (O : I → Finset G)
    (p t k : I) (h g z q : G) : Prop where
  old_q : v t q ≤ value v t (Ticket O t g z)
  own_q : v k q ≤ value v k (O p)
  own_h : v k h ≤ value v k (O p)
  own_d : Heads v k (Ticket O t g z) (value v k (O p))

namespace PStart
variable (F : PStart v C rank O p t m h u g z a b)
include F

theorem price (Z : Terminal v A t)
    (K : Trident C A t k e r (Ticket O t g z) (O m) Q)
    (old : ∀ i j, j ≠ t → Heads v i (A j) (value v i (O i)))
    (atom : Heads v t Q (v t h))
    (strict : value v k (O k) < value v k (Ticket O t g z))
    (qt : q ∈ A t) : Voucher v O p t k h g z q := by
  have L := F.toTwoLow
  have nn := L.trial.nn
  obtain ⟨X,block⟩ := Z.defect L.trial.no
  have bill := F.terminal_t K (fun _ => atom)
  obtain ⟨he,hr⟩ := L.two_exits Z block old K.core bill
  have no : k ∉ X := fun hk => block.at_hole nn hk
    (fun j hj => bill _ (fun e => hj (e ▸ block.pool)))
  obtain ⟨_,high,price⟩ := L.strict_buyers F.mixed F.zt strict
  have short (l : I) (hl : l ∈ X) :
      value v k (A l) < max (value v k (O p)) (value v k (O m)) := by
    apply lt_of_not_ge
    intro over
    apply no
    apply (mem_erase.mp (block.pull nn (i := k) hl ?_)).2
    intro j hj
    by_cases jk : j = k
    · rw [jk,K.left]
      exact fun y hy => (price y hy).le.trans over
    obtain ⟨w,_,eq⟩ := K.other j (fun eq => hj (eq ▸ block.pool)) jk
      (fun eq => hj (eq ▸ he)) (fun eq => hj (eq ▸ hr))
    rw [eq]
    exact bare_heads (((nn k h).trans high.le).trans over)
  have m_low := short e he
  rw [K.middle] at m_low
  have mp := (lt_max_iff.mp m_low).resolve_right (lt_irrefl _)
  have q_low := (atom_le nn k qt).trans_lt (short t block.pool)
  rw [max_eq_left mp.le] at q_low high price
  refine ⟨?_,q_low.le,high.le,fun y hy => (price y hy).le⟩
  apply le_of_not_gt
  intro big
  apply block.at_hole nn block.pool
  intro j hj
  have cap := bill j (fun eq => hj (eq ▸ block.pool))
  rw [K.left] at cap
  exact Heads.raise cap (big.le.trans (atom_le nn t qt))

theorem bare_price (D : Pose v O p t m (Ticket O t g z) (O m) A σ)
    (cx : x ∈ O p) (cy : y ∈ O p) (xy : x ≠ y) (pp : O p = {x,y})
    (src : OuterSource v O t A s) (np : σ s ≠ p) (nm : σ s ≠ m)
    (act : Slide v O t A B s {x,z}) :
    ∃ q k, A s = {q} ∧ q ∉ C ∧ B k = Ticket O t g z ∧ Voucher v O p t k h g z q := by
  have S : Parts C (Ticket O t g z) (insert y {x,z}) (O m) := by
    have cut := F.parts
    rw [pp,show (insert z {x,y} : Finset G) = insert y {x,z} by
      ext l;simp only [mem_insert,mem_singleton];tauto] at cut
    exact cut
  have fresh : y ∉ ({x,z} : Finset G) := by simp [xy.symm,F.pt_ne cy F.zt]
  obtain ⟨q,k,e,r,eq,out,Z,K,old⟩ := D.bare_terminal F.trial.nn F.paid S fresh
    F.guard (fun i => F.paid.efx i m) (F.toTwoLow.pair_guarded (F.pc cx) F.zc)
      src np nm act
  have kt : k ≠ t := by
    intro same
    have qd : q ∈ Ticket O t g z := by rw [← K.left,same,Function.update_self];simp
    exact out (F.parts.swap.core_middle qd)
  have own := K.left
  rw [Function.update_of_ne kt] at own
  exact ⟨q,k,eq,out,own,F.price Z K old (F.toTwoLow.at_high (F.pc cx) F.zc t)
    (F.owner (D.more.trans act.better) own) (by rw [Function.update_self];simp)⟩

end PStart

#print axioms PStart.price
#print axioms PStart.bare_price

end
end EFXNPlusFive.CommonTopMenu
