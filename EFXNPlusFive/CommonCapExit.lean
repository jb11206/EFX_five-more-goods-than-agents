import EFXNPlusFive.CommonCapTicket

/-! Bare-label exits for the large-alternate selector. Only p's
price may be reset. A failed bare payment is handled by an actual
supply path, not by presuming a globally payable source label. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem high_pair (nn : ∀ i g, 0 ≤ v i g) (top : Highest v C h) (sub : P ⊆ C)
    (pc : P.card = 2) (i : I) : Heads v i P (v i h) := by
  obtain ⟨a,b,_,e'⟩ := card_eq_two.mp pc
  rw [e'] at sub ⊢
  exact pair_heads nn (top.best i a (sub (by simp))) (top.best i b (sub (by simp)))

namespace Large
variable (L : Large v C rank O p t m h u g R e)
include L

theorem M : (O m).card = 2 := by rw [L.topPair,card_pair L.hu]

theorem ticket_pair (D : Book v O p t m R P σ) : P.card = 2 := by
  obtain ⟨a,ha,x,hx,eq,_⟩ := D.ok
  rw [eq,card_pair (L.ax ha hx)]

theorem fix_p (D : Book v O p t m R P σ) : σ p = p :=
  D.fixed _ (fun op => (distinct L.paid).1.symm (L.psource.no_entry (L.to_t op)))

theorem occupy (D : Book v O p t m R P σ) (jp : j ≠ p) (Q : Finset G) :
    board O p t m Q P (O m) (σ j) = seated O t P σ j := by
  have np : σ j ≠ p := fun e' => jp (σ.injective (e'.trans (L.fix_p D).symm))
  by_cases jm : σ j = m
  · simp [board,seated,swapIn,jm,(distinct L.paid).2.1.symm]
  simp [board,np,seated,swapIn,jm]

theorem at_p (D : Book v O p t m R P σ) (Q : Finset G) :
    board O p t m Q P (O m) (σ p) = Q := by simp [board,L.fix_p D]

theorem bare_end (D : Book v O p t m R P σ) (patch : Patch C Q P (O m))
    (high : v p h ≤ value v p Q) (pay : Early.Guarded v (seated O t P σ) Q)
    (qc : q ∉ C) (paid : ∀ j, v j q ≤ value v j (seated O t P σ j))
    (cap : v p q ≤ value v p Q) : False := by
  have hp := high_pair L.trial.nn L.highest patch.middle.2 (L.ticket_pair D)
  have hm := high_pair L.trial.nn L.highest patch.right.2 L.M
  have fund (j : I) : let Y := board O p t m Q P (O m) (σ j)
      v j h ≤ value v j Y ∧ Buys v Q P (O m) j (value v j Y) := by
    dsimp only
    by_cases jp : j = p
    · rw [jp,L.at_p D]
      exact ⟨high,self_heads L.trial.nn _ _,Heads.raise (hp _) high,Heads.raise (hm _) high⟩
    rw [L.occupy D jp]
    have highj := (L.paid.paid j h L.highest.label).trans (D.gain j)
    exact ⟨highj,pay j,Heads.raise (hp _) highj,Heads.raise (hm _) highj⟩
  obtain ⟨_,U⟩ := patch.paid_board L.trial.nn L.paid L.highest σ fund
  apply L.bare_free U qc
  intro j
  by_cases jp : j = p
  · rwa [jp,L.at_p D]
  rw [L.occupy D jp];exact paid j

theorem bare_trade (D : Book v O p t m R P σ) (patch : Patch C Q P (O m))
    (two : Q.card = 2) (high : v p h ≤ value v p Q)
    (ok : Trade v O p R Q) (oi : Only v O p m i)
    (bid : value v i (seated O t P σ i) < value v i Q) : False := by
  obtain ⟨s,q,sp,qc,receipt,paid,path⟩ := L.request D ok oi bid
  have hq := high_pair L.trial.nn L.highest patch.left.2 two
  by_cases cap : v p q ≤ value v p Q
  · exact L.bare_end D patch high (fun j => Heads.raise (hq j)
      ((L.paid.paid j _ L.highest.label).trans (D.gain j))) qc paid cap
  obtain ⟨τ,rt⟩ := route D.clear path
  have fp : τ p = p := by
    by_contra moved
    exact (OnSide.backward (rt.along p moved).2 oi).ne.1 rfl
  let ρ := (τ.trans (Equiv.swap s p)).trans σ
  let Y := fun j => board O p t m Q P (O m) (ρ j)
  have yp : Y p = {q} := by
    simpa [Y,ρ,fp] using (L.occupy D sp Q).trans receipt
  have yi : Y i = Q := by simpa [Y,ρ,rt.endslot] using L.at_p D Q
  have rest (j) (jp : j ≠ p) (ji : j ≠ i) : Y j = seated O t P σ (τ j) := by
    have js : τ j ≠ s := fun e' => ji (τ.injective (e'.trans rt.endslot.symm))
    have jnp : τ j ≠ p := fun e' => jp (τ.injective (e'.trans fp.symm))
    simpa [Y,ρ,Equiv.swap_apply_of_ne_of_ne js jnp] using L.occupy D jnp Q
  have retain (j) (jp : j ≠ p) : value v j (seated O t P σ j) ≤ value v j (Y j) := by
    by_cases ji : j = i
    · rw [ji,yi];exact bid.le
    rw [rest j jp ji]
    rcases rt.loose j ji with eq|up
    · rw [eq]
    exact le_of_lt up.2.2
  have cap' (j) : v j h ≤ value v j (Y j) := by
    by_cases jp : j = p
    · rw [jp,yp,value,sum_singleton]; exact high.trans (le_of_not_ge cap)
    exact (L.paid.paid j _ L.highest.label).trans ((D.gain j).trans (retain j jp))
  have hp := high_pair L.trial.nn L.highest patch.middle.2 (L.ticket_pair D)
  have hm := high_pair L.trial.nn L.highest patch.right.2 L.M
  obtain ⟨_,U⟩ := patch.paid_board L.trial.nn L.paid L.highest ρ
    (fun j => ⟨cap' j,(show Buys v Q P (O m) j (v j h) from ⟨hq j,hp j,hm j⟩).mono (cap' j)⟩)
  apply L.bare_free U qc
  intro j
  change v j q ≤ value v j (Y j)
  by_cases jp : j = p
  · rw [jp,yp,value,sum_singleton]
  exact (paid j).trans (retain j jp)

end Large
#print axioms Large.bare_end
#print axioms Large.bare_trade
end
end EFXNPlusFive.CommonTopMenu
