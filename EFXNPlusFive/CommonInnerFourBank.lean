import EFXNPlusFive.CommonInnerSponsor
import EFXNPlusFive.PaidFourClose

/-! Two-centre completion for the G-pair sweep. The two occupied
multi-good slots are actual pairs, not mere price tickets. Padding
the private bare label and seating a high pair produces the literal
four-pair entrance on the enlarged core. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {A : I → Finset G} {C F P : Finset G} {p m : I}

structure FourBank (v : I → G → ℝ) (C F P : Finset G) (R : Finset I)
    (A : I → Finset G) (p m : I) : Prop where
  sep : p ≠ m
  outsideP : p ∉ R
  outsideM : m ∉ R
  count : R.card = 2
  pair : ∀ i ∈ R, (A i).card = 2 ∧ A i ⊆ C
  bare : ∀ i, Other p m i → i ∉ R → ∃ x, x ∉ C ∧ A i = {x}
  bank : ∀ i, Other p m i → ∀ x ∈ C, v i x ≤ value v i (A i)
  unique : ∀ i j, Other p m i → Other p m j → ∀ x, x ∈ A i → x ∈ A j → i = j
  seat : ∀ i, Other p m i → Disjoint (A i) F
  outside : ∀ x ∉ C, ∃ i, Other p m i ∧ x ∈ A i

namespace FourBank
variable {R : Finset I} (s : FourBank v C F P R A p m)
include s

theorem mount {H K : Finset G}
    (hc : H.card = 2 ∧ H ⊆ C) (kc : K.card = 2 ∧ K ⊆ C)
    (hf : H ⊆ F) (kf : K ⊆ F) (dis : Disjoint H K)
    (hp : ∀ x ∈ C, v p x ≤ value v p H) (kp : ∀ x ∈ C, v m x ≤ value v m K) :
    ∃ B, PaidFour v C (insert p (insert m R)) B := by
  classical
  let B (i : I) := if i = p then H else if i = m then K else A i
  have bp : B p = H := by simp [B]
  have bm : B m = K := by simp [B,s.sep.symm]
  have rest (i) (hi : Other p m i) : B i = A i := by simp [B,hi.1,hi.2]
  refine ⟨B,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · have np : p ∉ insert m R := by simp [s.sep,s.outsideP]
    rw [card_insert_of_notMem np,card_insert_of_notMem s.outsideM,s.count]
  · intro i hi
    simp only [mem_insert] at hi
    rcases hi with rfl|rfl|hr
    · rwa [bp]
    · rwa [bm]
    rw [rest i ⟨fun eq => s.outsideP (eq ▸ hr),fun eq => s.outsideM (eq ▸ hr)⟩]
    exact s.pair i hr
  · intro i hi
    have off : Other p m i :=
      ⟨fun eq => hi (by simp [eq]),fun eq => hi (by simp [eq])⟩
    rw [rest i off]
    exact s.bare i off (fun h => hi (mem_insert_of_mem (mem_insert_of_mem h)))
  · intro x xc
    obtain ⟨i,hi,mem⟩ := s.outside x xc
    exact ⟨i,(rest i hi).symm ▸ mem⟩
  · intro i j x hi hj
    by_cases ip : i = p <;> by_cases jp : j = p
    · exact ip.trans jp.symm
    · subst i
      rw [bp] at hi
      by_cases jm : j = m
      · subst j
        exact (disjoint_left.mp dis hi (bm ▸ hj)).elim
      exact (disjoint_left.mp (s.seat j ⟨jp,jm⟩) ((rest j ⟨jp,jm⟩) ▸ hj) (hf hi)).elim
    · subst j
      rw [bp] at hj
      by_cases im : i = m
      · subst i
        exact (disjoint_left.mp dis hj (bm ▸ hi)).elim
      exact (disjoint_left.mp (s.seat i ⟨ip,im⟩) ((rest i ⟨ip,im⟩) ▸ hi) (hf hj)).elim
    by_cases im : i = m <;> by_cases jm : j = m
    · exact im.trans jm.symm
    · subst i
      exact (disjoint_left.mp (s.seat j ⟨jp,jm⟩) ((rest j ⟨jp,jm⟩) ▸ hj) (kf (bm ▸ hi))).elim
    · subst j
      exact (disjoint_left.mp (s.seat i ⟨ip,im⟩) ((rest i ⟨ip,im⟩) ▸ hi) (kf (bm ▸ hj))).elim
    exact s.unique i j ⟨ip,im⟩ ⟨jp,jm⟩ x ((rest i ⟨ip,im⟩) ▸ hi) ((rest j ⟨jp,jm⟩) ▸ hj)
  intro i x hx
  by_cases ip : i = p
  · subst i
    rw [bp]
    exact hp x hx
  by_cases im : i = m
  · subst i
    rw [bm]
    exact kp x hx
  rw [rest i ⟨ip,im⟩]
  exact s.bank i ⟨ip,im⟩ x hx

end FourBank
#print axioms FourBank.mount
end EFXNPlusFive.CommonTopMenu
