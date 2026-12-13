import EFXNPlusFive.CommonSwapTicket
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d : G} {Y : Finset I}


namespace SwapPost
variable (s : SwapPost v C rank O p t m h u g a b x y w z B ρ V)
include s

/-- All three actual replacement triples are covered on the original
winner's cone. The g-erased one uses an original price, whereas the
others use the two different retained families of the same winner. -/
theorem arm_cone
    (old : ∀ i, InX v O p t i → value v i {b,x,w} ≤ value v i (O i))
    (he : e ∈ ({b,g,x} : Finset G)) (xi : InX v O p t i)
    (path : Walk (Away v O t B) (ρ.symm p) i) :
    value v i (insert w (({b,g,x} : Finset G).erase e)) ≤ value v i (V i) := by
  rw [s.fixed i xi]
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · refine (mono_value s.trial.nn i ?_).trans (s.coneJ i path y s.toSwapTable.yt)
    have xy : x ≠ y := (mem_erase.mp s.toSwapTable.ye).1.symm
    have wy := s.toSwapTable.yw.symm
    refine insert_subset (mem_insert_of_mem (mem_erase.mpr ⟨wy,s.toSwapTable.wt⟩)) ?_
    intro d hd
    have among := (mem_insert.mp (mem_erase.mp hd).2).resolve_left (mem_erase.mp hd).1
    rcases mem_insert.mp among with rfl|d'
    · exact mem_insert_self _ _
    rw [mem_singleton.mp d']
    exact mem_insert_of_mem (mem_erase.mpr ⟨xy,s.label⟩)
  · refine (mono_value s.trial.nn i ?_).trans ((old i xi).trans (s.pose.rise i))
    intro d hd
    simp only [mem_insert,mem_singleton,mem_erase] at hd ⊢
    tauto
  refine (mono_value s.trial.nn i ?_).trans (s.coneB i path w s.toSwapTable.wt)
  intro d hd
  simp only [mem_insert,mem_singleton,mem_erase] at hd ⊢
  tauto

/-- Every deletion of the new ticket is priced at the post-rotation
receipt. In particular w+g uses the actual retained G bank. -/
theorem arm_heads (bank : ∀ f ∈ O t, Whole v O {b,f}) (he : e ∈ ({b,g,x} : Finset G)) :
    ∀ i, Other p m i →
      Heads v i (insert w (({b,g,x} : Finset G).erase e)) (value v i (V i)) := by
  intro i oi
  have two : (({b,g,x} : Finset G).erase e).card = 2 := by
    rw [card_erase_of_mem he,s.toTwoLow.swapped_size s.toSwapTable.bp s.label]
  apply pad_heads s.trial.nn two ((s.charged i e he).trans (s.retain i oi))
  intro f hf
  have hit := mem_of_mem_erase hf
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with b'|g'|x'
  · rw [b']; exact (bank w s.toSwapTable.wt i).trans (s.floor i oi)
  · rw [g',pair_comm g w]
    exact (s.allG w s.toSwapTable.wt i).trans (s.retain i oi)
  rw [x']
  have old : ({x,w} : Finset G) ⊆ O t := by simp [insert_subset,s.label,s.toSwapTable.wt]
  exact (mono_value s.trial.nn i old).trans ((s.toTwoLow.tsource i).trans (s.floor i oi))

end SwapPost
#print axioms SwapPost.arm_cone
#print axioms SwapPost.arm_heads
end EFXNPlusFive.CommonTopMenu
