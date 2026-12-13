import EFXNPlusFive.CommonBPad

/-! The alternative to padding a source in place: a second actual path
moves a disjoint ticket. Only one of the two released bare labels becomes
a deletion head. Its payment is checked at both centres. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


namespace Escrow
variable (E : Escrow v C rank O p t m h u g r x)
include E

theorem duo (F : Posted v O p t r u g J σ) (hs : BankSide v O p t s) (sr : s ≠ r)
    (os : O s = {y}) (prev : ∀ j, j ≠ p → v j y ≤ value v j (seated O r J σ j))
    (arr : Swing v O p t m (swapIn (swapIn O r J) s K) τ)
    (more : ∀ j, value v j (seated O r J σ j) ≤
        value v j (swapIn (swapIn O r J) s K (τ j)))
    (hc : c ∈ O p) (hz : z ∈ O t)
    (fork : (J = {c,u} ∧ K = Alt O t g z) ∨ (K = {c,u} ∧ J = Alt O t g z))
    (bid : value v k (O k) < value v k (Alt O t g z)) : False := by
  obtain ⟨e,he,_,pp⟩ := E.partner hc
  have payT := E.wins hz bid
  have choice : ∃ P M : Finset G, ∃ q, (q = x ∨ q = y) ∧
      ((P = {x} ∧ M = {y,e} ∧ q = y) ∨ (P = {x,e} ∧ M = {y} ∧ q = x) ∨
       (P = {y,e} ∧ M = {x} ∧ q = y)) ∧
      value v p (O p) ≤ value v p P ∧ v m x ≤ value v m M ∧
      v p q ≤ value v p P ∧ v m q ≤ value v m M := by
    by_cases ym : v m y ≤ v m x
    · have yp : value v p (O p) < v p y :=
        lt_of_not_ge (fun cost => E.pad_end F hs sr os prev cost ym)
      have money := atom_le E.trial.nn p (mem_insert_self y {e})
      exact ⟨{y,e},{x},y,.inr rfl,.inr (.inr ⟨rfl,rfl,rfl⟩),yp.le.trans money,
        by simp [value],money,by simpa [value] using ym⟩
    have cost := (lt_of_not_ge ym).le
    by_cases yp : v p y ≤ v p x
    · have money := atom_le E.trial.nn m (mem_insert_self y {e})
      exact ⟨{x},{y,e},y,.inr rfl,.inl ⟨rfl,rfl,rfl⟩,by simpa [value] using E.sought.le,
        cost.trans money,by simpa [value] using yp,money⟩
    have money := atom_le E.trial.nn p (mem_insert_self x {e})
    exact ⟨{x,e},{y},x,.inl rfl,.inr (.inl ⟨rfl,rfl,rfl⟩),E.sought.le.trans money,
      by simpa [value] using cost,money,by simpa [value] using cost⟩
  obtain ⟨P,M,q,qxy,pick,p0,m0,pq,mq⟩ := choice
  have payq (i : I) (ip : i ≠ p) : v i q ≤ value v i (seated O r J σ i) := by
    rcases qxy with e1|e1
    · rw [e1]; exact (E.privatePay i ip).trans (F.gain i)
    rw [e1]; exact prev i ip
  have paid := arr.bills (P:=P) (T:={h,z}) (M:=M) E.paid
    (test:=fun i l => BFunds v O t h g i l ∧ v i q ≤ l)
    ⟨E.budget p0,pq⟩ ⟨E.budget payT,by
      rcases qxy with qx|qy
      · rw [qx];exact (E.privatePay t (distinct E.paid).1.symm).trans payT
      have price := BPort.sheltered hs (.refl : Home v O t t)
      rw [qy]
      exact (show v t y ≤ value v t (O t) by simpa [os,value] using price).trans payT⟩
    ⟨E.fund m0,mq⟩
    fun i hi => ⟨E.budget (arr.gain i hi),(payq i fun eq => hi (by simp [eq])).trans (more i)⟩
  apply Swing.close5 (J:=J) (K:=K) (P:=P) (T:={h,z}) (M:=M)
    E.trial (E.bare E.side) E.label (E.bare hs) sr os _ _ τ
  · intro i
    obtain ⟨fund,buy⟩ := paid i
    have mixed := E.central fund.high (E.pcore hc) E.ucore
    have alt := fund.alt z hz
    have pad := pair_heads E.trial.nn buy ((E.highest.best i e (E.pcore he)).trans fund.high)
    have nn := (E.trial.nn i h).trans fund.high
    generalize Swing.Bill v (swapIn (swapIn O r J) s K) p t m τ P {h,z} M i = l
      at fund mixed alt pad nn ⊢
    refine ⟨?_,E.central fund.high E.highest.label (E.tcore hz),?_,?_⟩
    · rcases pick with ⟨eq,_⟩|⟨eq,_,yq⟩|⟨eq,_,yq⟩
      · rw [eq]; exact bare_heads nn
      · rw [eq,← yq];exact pad
      · rw [eq,← yq];exact pad
    · rcases pick with ⟨_,eq,yq⟩|⟨_,eq,_⟩|⟨_,eq,_⟩
      · rw [eq,← yq];exact pad
      · rw [eq]; exact bare_heads nn
      · rw [eq]; exact bare_heads nn
    rcases fork with ⟨e1,e2⟩|⟨e1,e2⟩
    · rw [e1,e2];exact ⟨mixed,alt⟩
    rw [e1,e2];exact ⟨alt,mixed⟩
  · intro a ha
    have pm : a = x ∨ a = y ∨ a = e → a ∈ P ∨ a ∈ M := by
      rcases pick with ⟨e1,e2,_⟩|⟨e1,e2,_⟩|⟨e1,e2,_⟩ <;>
        simp only [e1,e2,mem_insert,mem_singleton] <;> grind only
    have jk : a ∈ ({c,u} : Finset G) ∨ a ∈ Alt O t g z → a ∈ J ∨ a ∈ K := by
      rcases fork with ⟨e1,e2⟩|⟨e1,e2⟩ <;> rw [e1,e2] <;> grind only
    simp only [mem_insert,E.pad_parts.cover a,pp,mem_singleton,mem_erase,Alt] at ha jk ⊢
    grind only
  · have two : P.card + M.card ≤ 3 := by
      have e1 := cost_two x e
      have e2 := cost_two y e
      rcases pick with ⟨f1,f2,_⟩|⟨f1,f2,_⟩|⟨f1,f2,_⟩ <;>
        rw [f1,f2,card_singleton] <;> omega
    have both : J.card + K.card ≤ 5 := by
      have e3 := cost_two c u
      rcases fork with ⟨f1,f2⟩|⟨f1,f2⟩ <;> rw [f1,f2,E.three hz] <;> omega
    have two' := cost_two h z
    omega

theorem impossible (F : Posted v O p t r u g J σ) : False := by
  rcases F.ok with ⟨c,hc,rfl⟩|⟨z,hz,rfl⟩
  · apply E.fold_mixed hc F
    intro i hi z hz
    apply le_of_not_gt
    intro bid
    obtain ⟨s,y,τ,hs,sr,os,prev,arr,more⟩ :=
      E.release F hi (Or.inr ⟨z,hz,rfl⟩ : Offer O p t u g (Alt O t g z)) bid
    exact E.duo F hs sr os prev arr more hc hz (.inl ⟨rfl,rfl⟩) ((F.gain i).trans_lt bid)
  apply E.fold_alt hz F
  intro i hi c hc
  apply le_of_not_gt
  intro bid
  obtain ⟨s,y,τ,hs,sr,os,prev,arr,more⟩ :=
    E.release F hi (Or.inl ⟨c,hc,rfl⟩ : Offer O p t u g {c,u}) bid
  obtain ⟨k,orig⟩ := active F
  exact E.duo F hs sr os prev arr more hc hz (.inr ⟨rfl,rfl⟩) orig

theorem block (hi : BankSide v O p t i) (path : Home v O r i)
    (ok : Offer O p t u g J) (bid : value v i (O i) < value v i J) : False := by
  obtain ⟨_,_,F⟩ := E.start E.side hi path ok bid
  exact E.impossible F

end Escrow
#print axioms Escrow.block
end
end EFXNPlusFive.CommonTopMenu

