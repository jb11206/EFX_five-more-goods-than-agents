import EFXNPlusFive.CommonDepositOffer

/-! [1236] §1. Exact price tests for any actual positive private interior start. -/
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

theorem start_prices (U : Starting v O t m a u d f)
    (pay : ∀ l, InX v O p t l → v l f ≤ value v l (A l)) :
    v p f < v p w ∧ value v p {h,b} < v p f ∧ value v p {h,z} < v p f ∧ v m f < v m w := by
  have room (y r : G) : ({y,r} : Finset G).card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le y ({r} : Finset G)
  have bw (l : I) {n : ℝ} (hh : v l h ≤ n) (ww : v l w ≤ n) : Heads v l {w,b} n :=
    pair_heads D.trial.nn ww ((D.highest.best _ _ (D.pc D.ep)).trans hh)
  have hz (l : I) {n : ℝ} (hh : v l h ≤ n) : Heads v l {h,z} n :=
    Heads.raise (D.at_high D.toTwoLow.h_core (D.tc D.zt) l) hh
  have raw (l : I) {n : ℝ} {y : G} (hh : v l h ≤ n) : Heads v l {y} n :=
    bare_heads ((D.trial.nn l h).trans hh)
  have pw := (D.setup.cap p).trans D.price.le
  have tw := (D.quiet t (distinct D.paid).1.symm).trans D.t_bound.le
  have vm : v m f < v m w := by
    apply lt_of_not_ge
    intro bad
    have vp : v p w ≤ value v p {w,b} := atom_le D.trial.nn p (by simp)
    have mm : v m w ≤ value v m {f} := by simpa [value] using bad
    apply D.start_finish (P := {w,b}) (T := {h,z}) (M := {f}) U _ _ pay (.inr rfl)
      (pw.trans vp) vp D.t_bound.le tw (D.mh.trans mm) mm
    · exact fun l _ hh ww => ⟨bw l hh ww,hz l hh,raw l hh⟩
    · intro l hl; simp only [mem_insert,mem_singleton] at hl ⊢;tauto
    · rw [card_singleton]
      have n := room w b
      have m := room h z
      omega
  have vp : v p f < v p w := by
    apply lt_of_not_ge
    intro bad
    have pp : v p w ≤ value v p {f} := by simpa [value] using bad
    have mm : v m w ≤ value v m {w,b} := atom_le D.trial.nn m (by simp)
    apply D.start_finish (P := {f}) (T := {h,z}) (M := {w,b}) U _ _ pay (.inr rfl)
      (pw.trans pp) pp D.t_bound.le tw (D.mh.trans mm) mm
    · exact fun l _ hh ww => ⟨raw l hh,hz l hh,bw l hh ww⟩
    · intro l hl; simp only [mem_insert,mem_singleton] at hl ⊢;tauto
    · rw [card_singleton]
      have n := room w b
      have m := room h z
      omega
  have strict (e r : G) (orient : (e = b ∧ r = z) ∨ (e = z ∧ r = b)) :
      value v p {h,e} < v p f := by
    apply lt_of_not_ge
    intro cheap
    have ec : e ∈ C := orient.elim (fun a => a.1.symm ▸ D.pc D.ep) (fun a => a.1.symm ▸ D.tc D.zt)
    have rc : r ∈ C := orient.elim (fun a => a.2.symm ▸ D.tc D.zt) (fun a => a.2.symm ▸ D.pc D.ep)
    have pp : v p h ≤ value v p {h,e} := atom_le D.trial.nn p (by simp)
    have tf : v t f ≤ value v t {f,r} := atom_le D.trial.nn t (by simp)
    have mm : v m h ≤ value v m {w} := by simpa [value] using D.mh
    have mf : v m f ≤ value v m {w} := by simpa [value] using vm.le
    apply D.start_finish (P := {h,e}) (T := {f,r}) (M := {w}) U _ _ pay (.inl rfl)
      pp cheap (U.gains.le.trans tf) tf mm mf
    · exact fun l _ hh ff => ⟨Heads.raise (D.at_high D.toTwoLow.h_core ec l) hh,
        pair_heads D.trial.nn ff ((D.highest.best l r rc).trans hh),raw l hh⟩
    · intro l hl
      rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [mem_insert,mem_singleton] at hl ⊢ <;> tauto
    · rw [card_singleton]
      have n := room h e
      have m := room f r
      omega
  exact ⟨vp,strict b z (.inl ⟨rfl,rfl⟩),strict z b (.inr ⟨rfl,rfl⟩),vm⟩

end Deposit

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem private_prices (prot : R0.Protection) (U : Starting v O t m a u d f) :
    v p f < v p w ∧ value v p {h,b} < v p f ∧ value v p {h,z} < v p f ∧ v m f < v m w := by
  apply R0.start_prices U
  intro l lx
  simpa only [U.held,value,sum_singleton] using prot.labels l lx d U.path

end Rivals
#print axioms Deposit.start_prices
#print axioms Rivals.private_prices
end
end EFXNPlusFive.CommonTopMenu
