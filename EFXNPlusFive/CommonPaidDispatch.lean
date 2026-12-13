import EFXNPlusFive.CommonBDock
import EFXNPlusFive.CommonTopSole
import EFXNPlusFive.CommonTOnlyRegion

/-! Exhaustive original-price dispatch of the inside paid-G branch.
The named a arm is fixed by an actual t-only G bid, not by the
order of a remounted pair or a chosen high ticket. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G}
  {p t m : I} {rank : I → ℕ} {h u g : G}

theorem TwoLow.t_only_mark (s : TwoLow v C rank O p t m h u g) :
    ∃ a b j, O p = {a,b} ∧ a ≠ b ∧ TOnly v O p t m j ∧ value v j (O j) < value v j {a,g} := by
  obtain ⟨a,ha,j,jt,jp,jm,want,_⟩ := s.layout.low_sources.2.2
  obtain ⟨b,ne,pp⟩ := split_pair s.pair ha
  exact ⟨a,b,j,pp,ne,⟨jt,jp,jm⟩,want⟩

theorem TwoLow.paid_inside_dispatch (s : TwoLow v C rank O p t m h u g)
    (pd : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (R : ¬ HomeMixed v O p t u → False)
    (X : ∀ a b j i, HomeMixed v O p t u → O p = {a,b} → a ≠ b →
      TOnly v O p t m j → value v j (O j) < value v j {a,g} →
      ¬ Home v O t i → i ≠ p → value v i (O i) < value v i {a,u} → False)
    (P : ∀ a b, Sole v C rank O p t m h u g a b → False) : False := by
  have hm := s.inside
  by_cases mix : HomeMixed v O p t u
  · obtain ⟨a,b,j,ab,ne,jz,gWant⟩ := s.t_only_mark
    have ha : a ∈ O p := by rw [ab];simp
    have hb : b ∈ O p := by rw [ab];simp
    have only (i : I) (ip : i ≠ p) (c : G) (cp : c ∈ O p) :
        value v i {c,u} ≤ value v i (O i) := by
      by_cases it : Home v O t i
      · exact mix i it c cp
      rw [ab] at cp
      rcases mem_insert.mp cp with rfl|cp
      · exact le_of_not_gt fun ask => X c b j i mix ab ne jz gWant it ip ask
      rw [mem_singleton.mp cp]
      exact s.opposite_out hm mix pd ha hb ne jz.1 jz.2.1 jz.2.2 gWant ip
    obtain ⟨a,b,sole⟩ := s.dearest pd only
    exact P a b sole
  exact R mix

#print axioms TwoLow.paid_inside_dispatch
end EFXNPlusFive.CommonTopMenu
