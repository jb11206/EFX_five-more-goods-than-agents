import EFXNPlusFive.CommonSwapCost
import EFXNPlusFive.CommonPlainPost
import EFXNPlusFive.CommonSwapBills

/-!
# Final comparison with both actual paths [1545 §3]

Every head of the proposed four-label packet is now accounted for:
the ticket itself by sourcehood, each other head by the appropriate
interior or exterior test. The award is made on the same two-sided
assignment that generated the high path.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

namespace SwapPost
variable (s : SwapPost v C rank O p t m h u g a b x y w z B ρ V)
include s

theorem culmination
    (face : Facing v O V p t m (ρ.symm p) h y (insert w {b,g,x}))
    (cones : ∀ e ∈ ({b,g,x} : Finset G), ∀ i, InX v O p t i →
      Walk (Away v O t B) (ρ.symm p) i →
      value v i (insert w (({b,g,x} : Finset G).erase e)) ≤ value v i (V i))
    (bills : ∀ e ∈ ({b,g,x} : Finset G), ∀ i, Other p m i →
      Heads v i (insert w (({b,g,x} : Finset G).erase e)) (value v i (V i))) : False := by
  obtain ⟨⟨k,σ,grant⟩,home⟩ := face
  apply s.toSwapTable.offer s.rack grant
  · rw [s.active]
    intro i hi
    by_cases ti : Home v O t i
    · exact home i hi ti
    have xi : InX v O p t i := ⟨hi.1,ti⟩
    intro e he
    by_cases ew : e = w
    · rw [ew]
      have pay := grant.paid i hi
      rw [s.active] at pay
      exact (mono_value s.trial.nn _ (erase_insert_subset _ _)).trans pay
    have hd := (mem_insert.mp he).resolve_left ew
    rw [erase_insert_of_ne (Ne.symm ew)]
    exact s.outside grant hd (bills e hd) xi (cones e hd i xi)
  rw [s.active]
  exact heads_of_ge s.trial.nn ((s.four_low (.inl s.hm)).trans s.toSwapTable.mW.le)

end SwapPost

/-- In the genuine inside-m case, no original T+g pair can be disputed.
All intermediate orientations, charges and mounted assignments are
constructed above, not further hypotheses of this theorem. -/
theorem TwoLow.inner_g_absurd (s : TwoLow v C rank O p t m h u g)
    (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g}) : False := by
  obtain ⟨a,b,q,y,w,z,B,ρ,V,post,face,old,bank⟩ := s.plain_facing hm hx bid
  exact post.culmination face (fun _ he _ xi => post.arm_cone old he xi)
    (fun _ he => post.arm_heads bank he)

#print axioms SwapPost.culmination
#print axioms TwoLow.inner_g_absurd
end EFXNPlusFive.CommonTopMenu
