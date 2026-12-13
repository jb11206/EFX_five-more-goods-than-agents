import EFXNPlusFive.CommonSoftPort

/-! [1259], [1277] §1. In this weaker price regime the path
dichotomy yields a funded mixed exterior, not a contradiction.
The crucial missing payment is exactly the last enlargement at m. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


namespace SoftPort
variable (E : SoftPort v C rank O p t m h u g r x)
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
  obtain ⟨k,bid⟩ := Escrow.active F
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


theorem result (F : Posted v O p t r u g J σ) :
    (∃ c ∈ O p, J = {c,u}) ∧
    (∀ i, BankSide v O p t i →
      Heads v i (insert g (O t)) (value v i (seated O r J σ i))) ∧
    ¬ Heads v m (insert g (O t)) (v m x) := by
  rcases F.ok with ⟨c,hc,rfl⟩|⟨z,hz,rfl⟩
  · have quiet (i : I) (hi : BankSide v O p t i) (z : G) (hz : z ∈ O t) :
        value v i (Alt O t g z) ≤ value v i (seated O r {c,u} σ i) := by
      apply le_of_not_gt
      intro bid
      obtain ⟨s,y,τ,hs,sr,os,prev,arr,more⟩ :=
        E.release F hi (Or.inr ⟨z,hz,rfl⟩ : Offer O p t u g (Alt O t g z)) bid
      exact E.duo F hs sr os prev arr more hc hz (.inl ⟨rfl,rfl⟩) ((F.gain i).trans_lt bid)
    exact ⟨⟨c,hc,rfl⟩,fun i hi => E.pad_all (F.gain i) (quiet i hi),
      fun amp => E.fold_mixed amp hc F quiet⟩
  exfalso
  apply E.fold_alt hz F
  intro i hi c hc
  apply le_of_not_gt
  intro bid
  obtain ⟨s,y,τ,hs,sr,os,prev,arr,more⟩ :=
    E.release F hi (Or.inl ⟨c,hc,rfl⟩ : Offer O p t u g {c,u}) bid
  obtain ⟨k,orig⟩ := Escrow.active F
  exact E.duo F hs sr os prev arr more hc hz (.inr ⟨rfl,rfl⟩) orig

end SoftPort

theorem TwoLow.x_sponsor (L : TwoLow v C rank O p t m h u g)
    (inside : Home v O t m) (mix : HomeMixed v O p t u)
    (paid_g : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b) (tj : Home v O t j)
    (notp : ¬ Home v O p j) (notm : ¬ Home v O m j)
    (want : value v j (O j) < value v j {a,g})
    (ip : i ≠ p) (off : ¬ Home v O t i) (bid : value v i (O i) < value v i {a,u})
    (side : BankSide v O p t r) (path : Home v O r i) (old : O r = {x})
    (priv : ∀ k, k ≠ p → v k x ≤ value v k (O k)) (xp : value v p (O p) < v p x)
    (tv : value v m (O t) ≤ v m x) (hv : value v m {h,g} ≤ v m x) :
    ∃ σ, Posted v O p t r u g {a,u} σ ∧
      (∀ l, BankSide v O p t l →
        Heads v l (insert g (O t)) (value v l (seated O r {a,u} σ l))) ∧
      ¬ Heads v m (insert g (O t)) (v m x) := by
  have gate : BPort v C rank O p t m h u g :=
    ⟨L,inside,mix,paid_g,fun _ hz _ buy _ tk => L.alt_low paid_g hz buy tk⟩
  have low : SoftPort v C rank O p t m h u g r x :=
    ⟨gate,side,old,priv,xp,gate.pair_funds tv hv,fun _ hz _ he => L.p_order paid_g ha off bid hz he⟩
  obtain ⟨J,σ,F⟩ := gate.start side ⟨off,ip⟩ path
    (Or.inl ⟨a,ha,rfl⟩ : Offer O p t u g {a,u}) bid
  obtain ⟨⟨c,hc,eq⟩,quiet,fail⟩ := low.result F
  have outside : BankSide v O p t (σ.symm r) :=
    F.pre _ (by rw [σ.apply_symm_apply];exact side)
  have ac : c = a := by
    have choose := F.buyer (σ.apply_symm_apply r)
    rw [eq] at choose
    by_contra ne
    have cb : c = b := by rw [gate.top_pair ha hb ab] at hc;simpa [ne] using hc
    rw [cb] at choose
    exact (L.opposite_out inside mix paid_g ha hb ab tj notp notm want outside.2).not_gt choose
  subst c
  subst J
  exact ⟨σ,F,quiet,fail⟩

#print axioms SoftPort.result
#print axioms TwoLow.x_sponsor
end
end EFXNPlusFive.CommonTopMenu

