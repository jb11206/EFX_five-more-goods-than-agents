import EFXNPlusFive.CommonBFold

/-! When an exterior source's singleton is affordable at both centres
there is no second ticket. Pad that actual singleton in situ, using the
spare belonging to the occupied ticket type. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


namespace Escrow
variable (E : Escrow v C rank O p t m h u g r x)
include E

theorem pad (F : Posted v O p t r u g J σ) (hs : BankSide v O p t s) (sr : s ≠ r)
    (os : O s = {y}) (prev : ∀ j, j ≠ p → v j y ≤ value v j (seated O r J σ j))
    (yp : v p y ≤ value v p (O p)) (ym : v m y ≤ v m x)
    (pc : value v p (O p) ≤ value v p P) (tc : value v t (O t) ≤ value v t T) :
    ∀ i, let l := Swing.Bill v (swapIn (swapIn O r J) s {y,q}) p t m σ P T {x} i
         BFunds v O t h g i l ∧ v i y ≤ l := by
  have old := E.swing F
  have gain (i : I) : value v i (seated O r J σ i) ≤
      value v i (swapIn (swapIn O r J) s {y,q} (σ i)) := by
    apply mono_value E.trial.nn
    by_cases eq : σ i = s
    · simp [seated,eq,swapIn,sr,os]
    rw [swapIn_off _ eq];exact Subset.refl _
  have swing : Swing v O p t m (swapIn (swapIn O r J) s {y,q}) σ :=
    ⟨old.fp,old.ft,old.fm,fun i _ => (F.gain i).trans (gain i)⟩
  have td : v t y ≤ value v t (O t) := by
    have orig := BPort.sheltered hs (.refl : Home v O t t)
    simpa [os,value] using orig
  exact swing.bills (test:=fun i l => BFunds v O t h g i l ∧ v i y ≤ l)
    E.paid ⟨E.budget pc,yp.trans pc⟩ ⟨E.budget tc,td.trans tc⟩
    (by simpa only [value,sum_singleton] using And.intro (E.fund (le_refl _)) ym)
    fun i hi => ⟨E.budget ((F.gain i).trans (gain i)),
      (prev i (fun e => hi (by simp [e]))).trans (gain i)⟩

theorem pad_end (F : Posted v O p t r u g J σ) (hs : BankSide v O p t s) (sr : s ≠ r)
    (os : O s = {y}) (prev : ∀ j, j ≠ p → v j y ≤ value v j (seated O r J σ j))
    (yp : v p y ≤ value v p (O p)) (ym : v m y ≤ v m x) : False := by
  rcases F.ok with ⟨c,hc,rfl⟩ | ⟨z,hz,rfl⟩
  · obtain ⟨e,he,ce,pp⟩ := E.partner hc
    apply Swing.close5 (J:={c,u}) (P:={h,e}) (T:=O t) (M:={x}) (K:={y,g})
      E.trial (E.bare E.side) E.label (E.bare hs) sr os _ _ σ
    · intro i
      obtain ⟨fund,py⟩ := E.pad (q:=g) F hs sr os prev yp ym (E.hp_wins hc he ce) (le_refl _) i
      exact ⟨E.central fund.high E.highest.label (E.pcore he),fund.oldT,
        bare_heads ((E.trial.nn i h).trans fund.high),E.central fund.high (E.pcore hc) E.ucore,
        pair_heads E.trial.nn py ((E.highest.best i g E.toTwoLow.spare.mem).trans fund.high)⟩
    · intro a ha
      simp only [mem_insert,E.pad_parts.cover a,pp,mem_singleton] at ha ⊢
      grind only
    · rw [E.triple,card_singleton]
      have a := cost_two h e
      have b := cost_two c u
      have d := cost_two y g
      omega
  obtain ⟨k,bid⟩ := active F
  apply Swing.close5 (J:=Alt O t g z) (P:=O p) (T:={h,z}) (M:={x}) (K:={y,u})
    E.trial (E.bare E.side) E.label (E.bare hs) sr os _ _ σ
  · intro i
    obtain ⟨fund,py⟩ := E.pad (q:=u) F hs sr os prev yp ym (le_refl _) (E.wins hz bid) i
    exact ⟨Heads.raise (E.P_heads i) fund.high,E.central fund.high E.highest.label (E.tcore hz),
      bare_heads ((E.trial.nn i h).trans fund.high),fund.alt _ hz,
      pair_heads E.trial.nn py ((E.highest.best i u E.ucore).trans fund.high)⟩
  · intro a ha
    simp only [mem_insert,E.pad_parts.cover a,mem_singleton,mem_erase,Alt] at ha ⊢
    grind only
  · rw [E.pair,E.three hz,card_singleton]
    have a := cost_two h z
    have b := cost_two y u
    omega

end Escrow
#print axioms Escrow.pad_end
end
end EFXNPlusFive.CommonTopMenu

