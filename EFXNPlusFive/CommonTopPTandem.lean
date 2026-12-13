import EFXNPlusFive.CommonTopPEntry

/-! [980] The two-ticket test excludes an entirely paid P+z.
Domination to h+z also excludes a path from the current M holder. -/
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


namespace PStart
variable (F : PStart v C rank O p t m h u g z a b)
include F

theorem m_bill (i : I) : Heads v i (O m) (v i h) :=
  F.toTwoLow.atom_pair (F.paid.active m (by simp)).2 F.mc_two i

theorem terminal_t (K : Trident C A t d₀ e r (Ticket O t g z) (O m) Q)
    (atom : r ≠ t → Heads v t Q (v t h)) (j) (jt : j ≠ t) :
    Heads v t (A j) (value v t (A d₀)) := by
  rw [K.left]
  by_cases jd : j = d₀
  · rw [jd,K.left];exact covered F.trial.nn le_rfl
  by_cases je : j = e
  · rw [je,K.middle];exact Heads.raise (F.m_bill _) F.thigh
  by_cases jr : j = r
  · subst j;rw [K.right];exact Heads.raise (atom jt) F.thigh
  obtain ⟨q,_,eq⟩ := K.other _ jt jd je jr
  rw [eq];exact bare_heads ((F.trial.nn t h).trans F.thigh)

theorem tandem (Z : Terminal v A t)
    (K : Trident C A t d₀ e r (Ticket O t g z) (O m) Q)
    (old : ∀ i j, j ≠ t → Heads v i (A j) (value v i (O i)))
    (atom : r ≠ t → Heads v t Q (v t h))
    (strict : value v d₀ (O d₀) < value v d₀ (Ticket O t g z))
    (includeP : O p ⊆ Q) : False := by
  obtain ⟨_,high,price⟩ := F.toTwoLow.strict_buyers F.mixed F.zt strict
  apply F.toTwoLow.tandem_terminal Z old K.core (F.terminal_t K atom)
  intro j jt je jr
  rw [K.middle,K.right,max_comm]
  have grow := max_le_max (mono_value F.trial.nn d₀ includeP) (le_refl (value v d₀ (O m)))
  by_cases jd : j = d₀
  · rw [jd,K.left];exact fun y hy => (price y hy).le.trans grow
  obtain ⟨q,_,eq⟩ := K.other _ jt jd je jr
  rw [eq];exact bare_heads (((F.trial.nn d₀ h).trans high.le).trans grow)

theorem request (D : Pose v O p t m (Ticket O t g z) (O m) A σ) :
    ∃ x ∈ O p, ¬ Whole v A {x,z} := by
  by_contra bad
  have paid (x) (xp : x ∈ O p) : Whole v A {x,z} := by_contra (fun no => bad ⟨x,xp,no⟩)
  have guard : Early.Guarded v A (insert z (O p)) := fun i =>
    pad_heads F.trial.nn F.pair ((F.psource i).trans (D.rise i)) (fun x hx => paid x hx i)
  have screen : Early.Guarded v O (O m) := fun i => F.paid.efx i m
  have start : Seen v O (insert z (O p)) := ⟨p,mono_value F.trial.nn p (subset_insert ..)⟩
  have Z := D.terminal F.trial.nn F.paid F.parts F.guard screen guard start
  have old (i j) (jt : j ≠ t) :
      Heads v i (Function.update A t (insert z (O p)) j) (value v i (O i)) := by
    rw [Function.update_of_ne jt]
    exact D.old_heads F.paid F.guard screen j jt i
  exact F.tandem Z (D.trident F.paid _).swap old (fun no => (no rfl).elim)
    (F.owner D.more (D.left (σ.apply_symm_apply p))) (subset_insert ..)

theorem strict_X (D : Pose v O p t m (Ticket O t g z) (O m) A σ)
    (ha : x ∈ O p) (bid : value v k (A k) < value v k {x,z}) :
    value v k (A k) < value v k {h,z} ∧ ¬ Home v O t k :=
  ⟨bid.trans_le (major_pair F.trial.nn (F.toTwoLow.not_top F.zt)
    (F.highest.best k x (F.pc ha))),
    fun hk => ((F.mz ha D).at_home D.home k hk).not_gt bid⟩

theorem E_above (D : Pose v O p t m (Ticket O t g z) (O m) A σ)
    (ha : x ∈ O p) (bid : value v k (A k) < value v k {x,z}) :
    ∃ y ∈ insert u (O p), max (value v t {h,z}) (value v t (Ticket O t g z)) <
      value v t ((insert u (O p)).erase y) := by
  obtain ⟨strict,off⟩ := F.strict_X D ha bid
  obtain ⟨_,buy⟩ := F.strict
  exact F.toTwoLow.high_E F.mixed F.zt buy ((D.rise k).trans_lt strict) off

theorem not_m (D : Pose v O p t m (Ticket O t g z) (O m) A σ)
    (ha : x ∈ O p) (bid : value v k (A k) < value v k {x,z})
    (path : Walk (Away v O t A) s k) (sm : σ s = m) : False := by
  obtain ⟨strict,off⟩ := F.strict_X D ha bid
  obtain ⟨B,act⟩ := give D.clear path off strict
  obtain ⟨τ,next⟩ := D.shift_right F.paid sm act
  obtain ⟨y,_,price⟩ := F.E_above D ha bid
  have high := price.le.trans (mono_value F.trial.nn _ (erase_subset ..))
  have L := F.toTwoLow
  have S := (crossed L.pad_parts F.zt L.hg).flip
  have paid (i) : Buys v (Ticket O t g z) (insert u (O p)) {h,z} i (value v i (B i)) :=
    ((L.cross_old F.mixed F.zt i).mono (next.rise i)).swap.reverse.swap
  exact F.trial.no (next.finish_menu F.trial.nn F.paid S (Subset.refl _) (Subset.refl _) paid
    ⟨covered F.trial.nn ((le_max_right _ _).trans high),covered F.trial.nn le_rfl,
      covered F.trial.nn ((le_max_left _ _).trans high)⟩)

end PStart

#print axioms PStart.request
#print axioms PStart.not_m

end
end EFXNPlusFive.CommonTopMenu
