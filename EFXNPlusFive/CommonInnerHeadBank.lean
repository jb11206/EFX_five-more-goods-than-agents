import EFXNPlusFive.CommonInnerUpgrade

/-! Payments for literal alternate triple heads before and after the
left upgrade. No comparison with the whole alternate is used. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A B : I → Finset G} {C : Finset G}
  {p t m : I} {rank : I → ℕ} {h u g c z w : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem alt_heads_of_room (hw : w ∈ O t) (i : I) {room : ℝ}
    (tLow : value v i (O t) ≤ v i h) (hPay : value v i {h,g} ≤ room) :
    Heads v i (insert g ((O t).erase w)) room := by
  have short := (mono_value s.trial.nn i (erase_subset w (O t))).trans tLow
  have hz (x : G) (hx : x ∈ (O t).erase w) :
      value v i {x,g} ≤ room := by
    have xc := (s.paid.active t (by simp)).2 (mem_of_mem_erase hx)
    exact (major_pair s.trial.nn s.hg (s.highest.best i x xc)).trans hPay
  have two : ((O t).erase w).card = 2 := by rw [card_erase_of_mem hw,s.triple]
  apply pad_heads s.trial.nn two
    (short.trans ((atom_le s.trial.nn i (show h ∈ ({h,g} : Finset G) by simp)).trans hPay)) hz

theorem alt_heads_home (hw : w ∈ O t) (i : I) (hi : Home v O t i) :
    Heads v i (insert g ((O t).erase w)) (value v i (O i)) := by
  have two : ((O t).erase w).card = 2 := by rw [card_erase_of_mem hw,s.triple]
  apply pad_heads s.trial.nn two (s.paid.efx i t w hw)
  intro x hx
  exact s.shut_x (mem_of_mem_erase hx) i hi

theorem alt_heads_p (hw : w ∈ O t) :
    Heads v p (insert g ((O t).erase w)) (value v p (O p)) := by
  have two : ((O t).erase w).card = 2 := by rw [card_erase_of_mem hw,s.triple]
  apply pad_heads s.trial.nn two (s.paid.efx p t w hw)
  exact fun x hx => s.no_p_g (mem_of_mem_erase hx)

/-- A disputed alternate makes a concrete t path, wholly on the right
and avoiding m. Its true right assignment keeps old floors at every
other t-zone row, including when original singletons change owners. -/
theorem alt_root_perm (hw : w ∈ O t) {i : I} (hi : Home v O t i)
    (want : value v i (O i) < value v i (insert g ((O t).erase w)))
    (mp : Home v O p m) (low : ∀ k, Home v O p k → value v k (O t) ≤ v k h) :
    ∃ τ : Equiv.Perm I, Route (Arrow v O) t i τ ∧ τ m = m ∧
      (∀ j, ¬ Home v O t j → τ j = j) := by
  obtain ⟨notM,_,_⟩ := s.home_alternate_objection hw hi want mp low
  obtain ⟨τ,route⟩ := route s.trial.clear hi
  refine ⟨τ,route,?_,?_⟩
  · by_contra move
    exact notM (route.along m move).2
  intro j out
  by_contra move
  exact out (route.along j move).1

end TwoLow
#print axioms TwoLow.alt_heads_of_room
#print axioms TwoLow.alt_heads_home
#print axioms TwoLow.alt_heads_p
#print axioms TwoLow.alt_root_perm
end EFXNPlusFive.CommonTopMenu
