import EFXNPlusFive.CommonBPrice

/-! Closing the two detached ticket types with their actual awards.
A high E deletion is paid to m only *instead of* the price label x. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem cost_two (a b : G) : ({a,b} : Finset G).card ≤ 2 := by
  simpa only [card_singleton] using card_insert_le a ({b} : Finset G)

namespace BPort
variable (S : BPort v C rank O p t m h u g)
include S

theorem three (hz : z ∈ O t) : (Alt O t g z).card = 3 := by
  rw [Alt,card_insert_of_notMem (show g ∉ (O t).erase z from
    fun e => S.toTwoLow.spare.free t (mem_erase.mp e).2),card_erase_of_mem hz,S.triple]

theorem pad_all {l : ℝ} (old : value v i (O i) ≤ l)
    (backs : ∀ z ∈ O t, value v i (Alt O t g z) ≤ l) :
    Heads v i (insert g (O t)) l := by
  intro z hz
  by_cases zg : z = g
  · rw [zg,erase_insert (S.toTwoLow.spare.free t)]
    exact (S.tsource i).trans old
  rw [erase_insert_of_ne (Ne.symm zg)]
  exact backs z ((mem_insert.mp hz).resolve_left zg)

end BPort

namespace Escrow
variable (E : Escrow v C rank O p t m h u g r x)
include E

theorem fold_mixed (hc : c ∈ O p) (F : Posted v O p t r u g {c,u} σ)
    (quiet : ∀ i, BankSide v O p t i → ∀ z ∈ O t,
      value v i (Alt O t g z) ≤ value v i (seated O r {c,u} σ i)) : False := by
  obtain ⟨e,he,ce,pp⟩ := E.partner hc
  have ph := E.hp_wins hc he ce
  have swing := E.swing F
  apply Swing.close4 (J:={c,u}) (P:={h,e}) (T:=insert g (O t)) (M:={x})
    E.trial (E.bare E.side) E.label _ _ σ
  · have paid := swing.bills (P:={h,e}) (T:=insert g (O t)) (M:={x}) E.paid
      (test:=fun i l => v i h ≤ l ∧ Heads v i (insert g (O t)) l)
      ⟨(E.budget ph).high,E.pad_all ph fun z hz => (E.backs z hz).trans ph⟩
      ⟨(E.budget (mono_value E.trial.nn t (subset_insert g (O t)))).high,
        self_heads E.trial.nn _ _⟩
      (by
        have bound := E.ample (le_refl _)
        simpa only [value,sum_singleton] using And.intro bound.1
          (Heads.raise (self_heads E.trial.nn m (insert g (O t))) bound.2))
      (by
        intro i hi
        refine ⟨(E.budget (F.gain i)).high,E.pad_all (F.gain i) ?_⟩
        by_cases ti : Home v O t i
        · exact fun z hz => (E.alternate_shut E.paid_g hz i ti).trans (F.gain i)
        exact quiet i ⟨ti,fun eq => hi (by simp [eq])⟩)
    intro i
    obtain ⟨cap,full⟩ := paid i
    exact ⟨E.central cap E.highest.label (E.pcore he),full,
      bare_heads ((E.trial.nn i h).trans cap),E.central cap (E.pcore hc) E.ucore⟩
  · intro a ha
    simp only [mem_insert,E.pad_parts.cover a,pp,mem_singleton] at ha ⊢
    grind only
  · have pair := cost_two h e
    have pair' := cost_two c u
    have tr := card_insert_le g (O t)
    rw [E.triple] at tr
    rw [card_singleton]
    omega

theorem fold_high (hz : z ∈ O t) (F : Posted v O p t r u g (Alt O t g z) σ)
    (he : e ∈ insert u (O p))
    (dear : v m x ≤ value v m ((insert u (O p)).erase e)) : False := by
  obtain ⟨i,bid⟩ := active F
  have tpay := E.wins hz bid
  have pp := E.sought.le.trans (atom_le E.trial.nn p (mem_insert_self x {e}))
  have ep : e ∈ C := E.pad_parts.swap.core_middle he
  have card : ((insert u (O p)).erase e).card = 2 := by
    rw [card_erase_of_mem he,E.ethree]
  have part := (erase_subset e (insert u (O p))).trans E.pad_parts.swap.core_middle
  apply Swing.close4 (J:=Alt O t g z) (P:={x,e}) (T:={h,z})
    (M:=(insert u (O p)).erase e) E.trial (E.bare E.side) E.label _ _ σ
  · have paid := (E.swing F).bills (P:={x,e}) (T:={h,z}) (M:=(insert u (O p)).erase e) E.paid
      (test:=fun i l => BFunds v O t h g i l ∧ v i x ≤ l)
      ⟨E.budget pp,atom_le E.trial.nn p (mem_insert_self x {e})⟩
      ⟨E.budget tpay,(E.privatePay t (distinct E.paid).1.symm).trans tpay⟩
      ⟨E.fund dear,dear⟩
      (fun j hj => ⟨E.budget (F.gain j),
        (E.privatePay j (fun eq => hj (by simp [eq]))).trans (F.gain j)⟩)
    intro j
    obtain ⟨fund,sx⟩ := paid j
    exact ⟨pair_heads E.trial.nn sx ((E.highest.best _ _ ep).trans fund.high),
      E.central fund.high E.highest.label (E.tcore hz),
      Heads.raise (E.atom_pair part card j) fund.high,fund.alt z hz⟩
  · intro a ha
    simp only [mem_insert,E.pad_parts.cover a,mem_singleton,mem_erase,Alt] at ha ⊢
    grind only
  · rw [card,E.three hz]
    have pa := cost_two x e
    have pb := cost_two h z
    omega

theorem fold_alt (hz : z ∈ O t) (F : Posted v O p t r u g (Alt O t g z) σ)
    (quiet : ∀ i, BankSide v O p t i → ∀ c ∈ O p,
      value v i {c,u} ≤ value v i (seated O r (Alt O t g z) σ i)) : False := by
  have guard : Heads v m (insert u (O p)) (v m x) :=
    fun e he => le_of_not_gt (fun gt => E.fold_high hz F he gt.le)
  obtain ⟨i,bid⟩ := active F
  have tpay := E.wins hz bid
  have pp := mono_value E.trial.nn p (subset_insert u (O p))
  apply Swing.close4 (J:=Alt O t g z) (P:=insert u (O p)) (T:={h,z})
    (M:={x}) E.trial (E.bare E.side) E.label _ _ σ
  · have paid := (E.swing F).bills (P:=insert u (O p)) (T:={h,z}) (M:={x}) E.paid
      (test:=fun i l => BFunds v O t h g i l ∧ Heads v i (insert u (O p)) l)
      ⟨E.budget pp,self_heads E.trial.nn p _⟩
      ⟨E.budget tpay,pad_heads E.trial.nn E.pair ((E.psource t).trans tpay)
        fun c hc => (E.mixed t .refl c hc).trans tpay⟩
      (by simpa only [value,sum_singleton] using And.intro (E.fund (le_refl _)) guard)
      (by
        intro j hj
        refine ⟨E.budget (F.gain j),pad_heads E.trial.nn E.pair
          ((E.psource j).trans (F.gain j)) ?_⟩
        by_cases tj : Home v O t j
        · exact fun c hc => (E.mixed j tj c hc).trans (F.gain j)
        exact quiet j ⟨tj,fun eq => hj (by simp [eq])⟩)
    intro j
    obtain ⟨fund,all⟩ := paid j
    exact ⟨all,E.central fund.high E.highest.label (E.tcore hz),
      bare_heads ((E.trial.nn j h).trans fund.high),fund.alt z hz⟩
  · intro a ha
    simp only [mem_insert,E.pad_parts.cover a,mem_singleton,mem_erase,Alt] at ha ⊢
    grind only
  · rw [E.ethree,E.three hz,card_singleton]
    have pb := cost_two h z
    omega

end Escrow
#print axioms Escrow.fold_mixed
#print axioms Escrow.fold_alt
end
end EFXNPlusFive.CommonTopMenu

