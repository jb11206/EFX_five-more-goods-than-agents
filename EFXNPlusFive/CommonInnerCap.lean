import EFXNPlusFive.CommonInnerBills

/-! Mixed-winner prices when the actual h+g can buy every head of E
at m. If the current mixed pair were a source, the physical upgrade
to the full E already gives a complete board. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A W : I → Finset G} {C : Finset G}
  {p t m r : I} {rank : I → ℕ} {h u g c e : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem mixed_if_paid_left (pose : Pose v O p t m {c,u} (O m) A σ)
    (cp : c ∈ O p) (hm : Home v O t m) (home : HomeMixed v O p t u)
    (tLow : value v m (O t) ≤ v m h)
    (big : Heads v m (insert u (O p)) (value v m {h,g}))
    (paid : ∀ i, ¬ Home v O t i → σ i ≠ p →
      ∀ x ∈ O p, value v i {x,u} ≤ value v i (A i)) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  let E := insert u (O p)
  let H : Finset G := {h,g}
  let B (i : I) := board O p t m E (O t) H (σ i)
  have parts := s.pad_parts
  have hg : H ⊆ C := insert_subset s.highest.label (singleton_subset_iff.mpr s.spare.mem)
  have Hheads (i : I) : Heads v i H (value v i (O i)) :=
    pair_guard hg (card_pair s.hg) s.paid.paid i
  have Theads (i : I) : Heads v i (O t) (value v i (O i)) := s.paid.efx i t
  have Csub : ({c,u} : Finset G) ⊆ E := by simp [E,insert_subset,cp]
  apply board_finish s.trial.nn s.paid parts σ
  intro i
  change Buys v E (O t) H i (value v i (B i))
  by_cases im : i = m
  · subst i
    obtain ⟨_,pm,tm⟩ := distinct s.paid
    have bm : B m = H := by simp [B,board,pose.frozen m hm,pm.symm,tm.symm]
    rw [bm]
    have floor : v m h ≤ value v m H := atom_le s.trial.nn _ (by simp [H])
    exact ⟨big,heads_of_ge s.trial.nn (tLow.trans floor),self_heads s.trial.nn _ _⟩
  have nm : σ i ≠ m := fun eq => im (σ.injective (eq.trans (pose.frozen m hm).symm))
  by_cases ip : σ i = p
  · have eq : B i = E := by simp [B,board,ip]
    have carry : value v i (O i) ≤ value v i (B i) := (pose.rise i).trans (by rw [pose.left ip,eq]; exact mono_value s.trial.nn _ Csub)
    exact ⟨by rw [eq]; exact self_heads s.trial.nn _ _,Heads.raise (Theads i) carry,Heads.raise (Hheads i) carry⟩
  have eq : B i = A i := by
    rw [pose.mounts]
    simp [B,board,Function.comp_apply,ip,nm]
  rw [eq]
  have carry := pose.rise i
  refine ⟨pad_heads s.trial.nn s.pair ((s.psource i).trans carry) ?_,
    Heads.raise (Theads i) carry,Heads.raise (Hheads i) carry⟩
  intro x xp
  by_cases hi : Home v O t i
  · rw [pose.home i hi]
    exact home i hi x xp
  exact paid i hi ip x xp

theorem mixed_cap_market_paid (pose : Pose v O p t m {c,u} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (hm : Home v O t m)
    (home : HomeMixed v O p t u) (tLow : value v m (O t) ≤ v m h)
    (big : Heads v m (insert u (O p)) (value v m {h,g}))
    (legal : Finset G → (I → Finset G) → Prop)
    (best : ∀ Q W τ, Pose v O p t m Q (O m) W τ → legal Q W →
      ¬ (Rise v A W ∧ ∃ j, value v j (A j) < value v j (W j)))
    (admit : ∀ W, legal {e,u} W) :
    ∀ j, ¬ Home v O t j → value v j {h,g} ≤ value v j (A j) := by
  have other := s.mixed_winner_other_paid pose pe ne hm tLow legal best admit
  have exclude (r) (src : OuterSource v O t A r) : σ r ≠ p := by
    intro rp
    apply s.trial.no
    apply s.mixed_if_paid_left pose (by rw [pe];simp) hm home tLow big
    intro i out _ x xp
    rw [pe,mem_insert,mem_singleton] at xp
    rcases xp with rfl|rfl
    · have here := src.2 i out
      rwa [pose.left rp] at here
    exact other i out
  exact s.mixed_winner_high_paid pose pe ne hm tLow exclude

end TwoLow
#print axioms TwoLow.mixed_if_paid_left
#print axioms TwoLow.mixed_cap_market_paid
end EFXNPlusFive.CommonTopMenu
