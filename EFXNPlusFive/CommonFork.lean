import EFXNPlusFive.CommonCap

/-! A mixed request in the old t cone. Paying it and an outside
alternate simultaneously gives an exact priority inequality and
the high pair dominating all four deletion heads at p. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

structure Fork (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g c e : G) (k : I) : Prop
    extends InsideGate v C rank O p t m h u g where
  pp : O p = {c,e}
  ce : c ≠ e
  home : Home v O t k
  offer : value v k (O k) < value v k {c,u}

theorem InsideGate.fork (S : InsideGate v C rank O p t m h u g) :
    ∃ c e k, Fork v C rank O p t m h u g c e k := by
  have bad := S.mixed
  unfold HomeMixed at bad
  push Not at bad
  obtain ⟨k,tk,c,hc,bid⟩ := bad
  obtain ⟨e,ce,pp⟩ := split_pair S.pair hc
  exact ⟨c,e,k,S,pp,ce,tk,bid⟩

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem quad_heads {w' : ℝ} (ng : g ∉ O t) (pt : value v i (O t) ≤ w')
    (alt : ∀ x ∈ O t, value v i (Alt O t g x) ≤ w') :
    Heads v i (insert g (O t)) w' := by
  intro x hx
  by_cases gx : g = x
  · rwa [← gx,erase_insert ng]
  rw [erase_insert_of_ne gx]
  exact alt x ((mem_insert.mp hx).resolve_left (Ne.symm gx))

namespace Fork
variable (F : Fork v C rank O p t m h u g c e k)
include F

theorem cp : c ∈ O p := by rw [F.pp];simp
theorem ep : e ∈ O p := by rw [F.pp];simp
theorem he : h ≠ e := fun eq =>
  (distinct F.paid).2.1 (F.paid.unique p m _ F.ep (eq ▸ F.toTwoLow.at_m))
theorem cu : c ≠ u := F.distinct_pu F.cp
theorem avoid : ¬ Home v O m k := (F.mixed_buyer F.cp F.offer).2.1
theorem edge : Arrow v O k m := by
  unfold Arrow
  rw [F.topPair]
  exact F.offer.trans_le (major_pair F.trial.nn F.toTwoLow.hu (F.highest.best k c (F.pc F.cp)))

theorem quad : Parts C {h,e} (insert g (O t)) {c,u} := by
  have eg : e ≠ g := fun eq => F.toTwoLow.spare.free p (eq ▸ F.ep)
  have base := F.toTwoLow.pad_parts.swap
  rw [F.pp,show ({u,c,e} : Finset G) = {e,c,u} by ext;simp only [mem_insert,mem_singleton];tauto]
    at base
  have shift := base.release (show e ∉ ({c,u} : Finset G) by simp [F.ce.symm,F.distinct_pu F.ep])
  rw [show ({e,h,g} : Finset G) = {g,h,e} by ext;simp only [mem_insert,mem_singleton];tauto]
    at shift
  exact shift.back (by simp [F.toTwoLow.hg.symm,eg.symm])

theorem hpay (i : I) : v i h ≤ value v i {h,e} := atom_le F.trial.nn i (by simp)

theorem floor : value v p (O p) ≤ value v p {h,e} := by
  rw [F.pp,pair_price _ _ F.ce,pair_price _ _ F.he]
  exact add_le_add (F.highest.best p c (F.pc F.cp)) le_rfl

theorem alt_patch (hz : z ∈ O t) : Patch C (Alt O t g z) {c,u} {h,e} := by
  have B := F.quad.reverse.swap
  have sub := insert_subset_insert g (erase_subset z (O t))
  exact (B.swap.into (card_pair F.cu).ge (by rw [F.alt_three hz];decide)
    (card_pair F.he).ge sub).swap

theorem order : rank m < rank p ∧ rank m < rank t ∧ value v m {h,e} < value v m (O m) := by
  obtain ⟨z,hz,i,bid⟩ := F.toTwoLow.alternate_buyer
  have off : ¬ Home v O t i := fun ti => (F.alt_home hz i ti).not_gt bid
  have hm : ¬ Home v O m i := fun mi => off (F.inside.trans mi)
  obtain ⟨A,σ,D⟩ := F.place hz bid
  have low := (F.low hz D F.inside).1
  have arm := F.at_high (F.pc F.cp) F.uc
  have high := F.at_high F.toTwoLow.h_core (F.pc F.ep)
  exact F.priority F.paid (F.alt_patch hz)
    (fun j => ⟨F.alt_heads hz j,Heads.raise (arm _) (F.setup.cap j),Heads.raise (high _) (F.setup.cap j)⟩)
    (F.origin off) F.home off hm F.avoid bid F.offer
    ⟨F.hpay m,heads_of_ge F.trial.nn (low.le.trans (F.hpay m)),
      Heads.raise (arm _) (F.hpay m), self_heads F.trial.nn _ _⟩

theorem p_heads : Heads v p (insert g (O t)) (value v p {h,e}) :=
  quad_heads (F.toTwoLow.spare.free t) ((F.tsource p).trans F.floor)
    (fun _ hz => F.p_cap F.order.1 hz F.ep)

end Fork
#print axioms Fork.p_heads
end
end EFXNPlusFive.CommonTopMenu
