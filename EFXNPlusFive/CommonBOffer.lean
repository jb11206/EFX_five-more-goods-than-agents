import EFXNPlusFive.CommonBPost

/-! [1107] The finite detached selector. The ticket is always in a
specified exterior slot. Every genuine change is a strict gain over the
original receipt, so even the current holder is an original buyer.
A second ticket can be supplied only from an actual exterior singleton. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


def BankSide (v : I → G → ℝ) (O : I → Finset G) (p t i : I) : Prop :=
  ¬ Home v O t i ∧ i ≠ p

def Offer (O : I → Finset G) (p t : I) (u g : G) (J : Finset G) : Prop :=
  (∃ c ∈ O p, J = {c,u}) ∨ (∃ z ∈ O t, J = Alt O t g z)

abbrev Posted (v : I → G → ℝ) (O : I → Finset G) (p t r : I) (u g : G)
    (J : Finset G) (σ : Equiv.Perm I) :=
  Chosen v O r (BankSide v O p t) (Offer O p t u g) J σ

structure BPort (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g : G) : Prop
    extends TwoLow v C rank O p t m h u g where
  inside : Home v O t m
  mixed : HomeMixed v O p t u
  paid_g : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i)
  low : ∀ z ∈ O t, ∀ i, value v i (O i) < value v i (Alt O t g z) →
    ∀ k, Home v O t k → value v k (Alt O t g z) < v k h

namespace BPort

variable (S : BPort v C rank O p t m h u g)
include S

theorem bare (hr : BankSide v O p t r) : r ∉ ({p,t,m} : Finset I) := by
  have rt : r ≠ t := fun e => hr.1 (e.symm ▸ (.refl : Home v O t t))
  have rm : r ≠ m := fun e => hr.1 (e.symm ▸ S.inside)
  simp [hr.2,rt,rm]

omit S [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem sheltered (hr : BankSide v O p t r) (hi : Home v O t i) :
    value v i (O r) ≤ value v i (O i) :=
  le_of_not_gt (fun edge => hr.1 (hi.tail edge))

theorem start (hr : BankSide v O p t r) (hi : BankSide v O p t i)
    (path : Home v O r i) (ok : Offer O p t u g J)
    (bid : value v i (O i) < value v i J) : ∃ K σ, Posted v O p t r u g K σ := by
  apply choose_mount
  obtain ⟨σ,rt⟩ := route (show Clear (Arrow v O) from S.trial.clear) path
  refine ⟨J,σ,ok,?_,?_⟩
  · intro l out
    by_contra moved
    obtain ⟨rl,li⟩ := rt.along l moved
    exact out ⟨fun tl => hi.1 (tl.trans li),
      fun lp => hr.2 (S.psource.no_entry (lp ▸ rl))⟩
  intro l
  by_cases li : l = i
  · subst l
    right
    rwa [seated_at rt.endslot]
  have lr : σ l ≠ r := fun e => li (σ.injective (e.trans rt.endslot.symm))
  rcases rt.loose l li with e|gain
  · exact .inl ⟨e,fun eq => lr (e.trans eq)⟩
  exact .inr (by rw [seated_off lr]; exact gain)

theorem swing (F : Posted v O p t r u g J σ) :
    Swing v O p t m (swapIn O r J) σ :=
  ⟨F.fixed p (fun x => x.2 rfl),F.fixed t (fun x => x.1 .refl),
    F.fixed m (fun x => x.1 S.inside),fun i _ => F.gain i⟩

theorem release (F : Posted v O p t r u g J σ)
    (hi : BankSide v O p t i) (ok : Offer O p t u g K)
    (bid : value v i (seated O r J σ i) < value v i K) :
    ∃ s y τ, BankSide v O p t s ∧ s ≠ r ∧ O s = {y} ∧
      (∀ j, j ≠ p → v j y ≤ value v j (seated O r J σ j)) ∧
      Swing v O p t m (swapIn (swapIn O r J) s K) τ ∧
      (∀ j, value v j (seated O r J σ j) ≤
        value v j (swapIn (swapIn O r J) s K (τ j))) := by
  obtain ⟨k,src,path⟩ := source_path F.clear i
  have hk := OnSide.backward path hi
  have off : σ k ≠ r := fun e => (F.switch_forbidden e hk ok path).not_gt bid
  have side := F.stays k hk
  obtain ⟨y,_,old⟩ := S.paid.bare _ (S.bare side)
  obtain ⟨ρ,rt⟩ := route F.clear path
  let τ := ρ.trans σ
  let Q := swapIn (swapIn O r J) (σ k) K
  have ends : τ i = σ k := congrArg σ rt.endslot
  have keep (j : I) (out : ¬ BankSide v O p t j) : τ j = j := by
    have hj : ρ j = j := by
      by_contra ne
      exact out (OnSide.forward (rt.along j ne).1 hk)
    exact (congrArg σ hj).trans (F.fixed _ out)
  have rise (j : I) : value v j (seated O r J σ j) ≤ value v j (Q (τ j)) := by
    by_cases ji : j = i
    · subst j
      simpa only [Q,ends,swapIn_self] using bid.le
    have ne : τ j ≠ σ k := fun e => ji (τ.injective (e.trans ends.symm))
    rw [show Q (τ j) = seated O r J σ (ρ j) from swapIn_off K ne]
    rcases rt.loose j ji with e|gain
    · rw [e]
    exact le_of_lt gain.2.2
  refine ⟨σ k,y,τ,side,off,old,?_,⟨keep p (fun x => x.2 rfl),
      keep t (fun x => x.1 .refl),keep m (fun x => x.1 S.inside),
      fun j _ => (F.gain j).trans (rise j)⟩,rise⟩
  intro j jp
  by_cases home : Home v O t j
  · have oldpay := (sheltered side home).trans (F.gain j)
    simpa [old,value] using oldpay
  have no : value v j (seated O r J σ k) ≤ value v j (seated O r J σ j) :=
    le_of_not_gt (fun e => src j ⟨⟨home,jp⟩,hk,e⟩)
  simpa only [seated_off off,old,value,sum_singleton] using no

end BPort
#print axioms BPort.start
#print axioms BPort.release
end
end EFXNPlusFive.CommonTopMenu

