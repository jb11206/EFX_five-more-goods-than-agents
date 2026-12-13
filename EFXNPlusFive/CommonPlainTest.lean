import EFXNPlusFive.CommonPlainMotion

/-! Free p on the true terminal board. Give its old private singleton
to m, and pass M to an actual strict buyer by the old t path. The
occupied exterior packet may be enlarged in place from D to P. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

structure PlainTest (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t : I) (h : G) (P Q : Finset G) (V : I → Finset G) : Prop where
  pool : V p = Q
  unique : ∀ i j x, x ∈ V i → x ∈ V j → i = j
  seats : ∀ i, i ≠ p → Can v h P V p i i
  side : ∀ i, ¬ Home v O t i → i ≠ p →
    V i = P ∨ ∃ j z, ¬ Home v O t j ∧ z ∉ C ∧ V i = {z} ∧ O j = {z}
  no : ∀ ρ : Equiv.Perm I, (∀ i, Can v h P V p i (ρ i)) → False

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_test_exact (hm : Home v O t m) (tk : Home v O t k) (cp : c ∈ O p)
    (bid : value v k (O k) < value v k {c,u})
    (pose : Pose v O p t m D (O m) A σ) (parts : Parts C P Q (O m))
    (sub : D ⊆ P) (dc : 2 ≤ D.card) (bare : A p = {z}) (big : v m h ≤ v m z)
    (payP : Early.Guarded v A P) (payQ : Early.Guarded v A Q)
    (low : ∀ i, Home v O t i → value v i P < v i h ∧ value v i Q < v i h) :
    ∃ V, ∃ ρ : Equiv.Perm I, PlainTest v C O p t h P Q V ∧ V = board O p t m P Q (O m) ∘ ρ ∧ ρ k = m := by
  let base := s.inside_setup hm
  obtain ⟨pt,pm,tm⟩ := distinct s.paid
  have pout : ¬ Home v O t p := fun path => pt (s.psource.no_entry path).symm
  have km : Arrow v O k m := by
    unfold Arrow
    rw [s.topPair]
    exact bid.trans_le (major_pair s.trial.nn s.hu
      (s.highest.best k c ((s.paid.active p (by simp)).2 cp)))
  obtain ⟨τ,rt⟩ := route (show Clear (Arrow v O) from s.trial.clear) tk
  have keep (i : I) (out : ¬ Home v O t i) : τ i = i :=
    by_contra fun ne => out (rt.along i ne).1
  have stay : τ m = m :=
    by_contra fun ne => no_loop s.trial.clear (rt.along m ne).2 km
  let δ := (Equiv.swap p t).trans (Equiv.swap p m)
  have dp : δ p = t := by simp [δ,Equiv.swap_apply_of_ne_of_ne pt.symm tm]
  have dm : δ m = p := by simp [δ,Equiv.swap_apply_of_ne_of_ne pm.symm tm.symm]
  have dt : δ t = m := by simp [δ]
  have fix (i : I) (ip : i ≠ p) (im : i ≠ m) (it : i ≠ t) : δ i = i := by
    simp [δ,Equiv.swap_apply_of_ne_of_ne ip im,Equiv.swap_apply_of_ne_of_ne ip it]
  let ρ := (τ.trans δ).trans σ
  let Z := board O p t m P Q (O m)
  let F := Z ∘ ρ
  have whereF (i : I) : F i = Z (σ (δ (τ i))) := rfl
  have pool : F p = Q := by rw [whereF,keep p pout,dp,pose.frozen.hole]; simp [Z,board,pt.symm]
  have slot (i : I) (out : ¬ Home v O t i) (ip : i ≠ p) : F i = Z (σ i) := by
    have im : i ≠ m := fun e => out (e.symm ▸ hm)
    have it : i ≠ t := fun e => out (e ▸ (.refl : Home v O t t))
    rw [whereF,keep i out,fix i ip im it]
  have old (i : I) (out : ¬ Home v O t i) (ip : σ i ≠ p) : Z (σ i) = A i := by
    have it : σ i ≠ t := fun e => pose.frozen.out out (e ▸ (.refl : Home v O t t))
    have im : σ i ≠ m := fun e => pose.frozen.out out (e.symm ▸ hm)
    rw [pose.aside ip im]
    simp [Z,board,ip,it,im]
  have atM : F m = {z} := by
    have off : σ p ≠ p := by
      intro slot'
      rw [← pose.left slot',bare,card_singleton] at dc
      omega
    rw [whereF,stay,dm,old p pout off,bare]
  have homeHigh (i : I) (hi : Home v O t i) : v i h ≤ value v i (F i) := by
    by_cases im : i = m
    · subst i
      simpa only [atM,value,sum_singleton] using big
    apply (base.cap i).trans
    by_cases ik : i = k
    · subst i
      rw [whereF,rt.endslot,dt,pose.frozen m hm]
      have pay : value v k (O k) ≤ value v k (O m) := le_of_lt km
      simpa [Z,board,pm.symm,tm.symm] using pay
    have live : Home v O t (τ i) ∧ value v i (O i) ≤ value v i (O (τ i)) := by
      rcases rt.loose i ik with eq|edge
      · rw [eq]; exact ⟨hi,le_rfl⟩
      exact ⟨hi.tail edge,le_of_lt edge⟩
    have np : τ i ≠ p := fun e => pout (e ▸ live.1)
    have nm : τ i ≠ m := fun e => im (τ.injective (e.trans stay.symm))
    have nt : τ i ≠ t := fun e => ik (τ.injective (e.trans rt.endslot.symm))
    rw [whereF,fix (τ i) np nm nt,pose.frozen _ live.1]
    simpa [Z,board,np,nm,nt] using live.2
  obtain ⟨_,unique⟩ := board_real s.paid parts
  have final : ρ k = m := by change σ (δ (τ k)) = m; rw [rt.endslot,dt,pose.frozen m hm]
  refine ⟨F,ρ,?_,rfl,final⟩
  refine ⟨pool,fun i j x hi hj => ρ.injective (unique _ _ x hi hj),?_,?_,?_⟩
  · intro i ip
    unfold Can
    rw [pool]
    by_cases hi : Home v O t i
    · have high := homeHigh i hi
      have cheap := low i hi
      exact ⟨high,heads_of_ge s.trial.nn (cheap.1.le.trans high),
        heads_of_ge s.trial.nn (cheap.2.le.trans high)⟩
    have floor : value v i (A i) ≤ value v i (F i) := by
      rw [slot i hi ip]
      by_cases own : σ i = p
      · rw [pose.left own,own]
        simpa [Z,board] using mono_value s.trial.nn i sub
      rw [old i hi own]
    exact ⟨((base.cap i).trans (pose.rise i)).trans floor,
      Heads.raise (payP i) floor,Heads.raise (payQ i) floor⟩
  · intro i out ip
    rw [slot i out ip]
    by_cases own : σ i = p
    · left; simp [Z,board,own]
    have im : σ i ≠ m := fun e => pose.frozen.out out (e.symm ▸ hm)
    obtain ⟨y,yc,as⟩ := pose.aside_mem s.paid out own im
    exact Or.inr ⟨σ i,y,pose.frozen.out out,yc,(old i out own).trans as,
      (pose.aside own im).symm.trans as⟩
  intro π buy
  apply s.trial.no
  apply board_finish s.trial.nn s.paid parts (π.trans ρ)
  intro i
  have price := buy i
  unfold Can at price
  rw [pool] at price
  exact ⟨price.2.1,price.2.2,Heads.raise (base.M_heads i) price.1⟩

theorem plain_test (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (pose : Pose v O p t m D (O m) A σ) (parts : Parts C P Q (O m))
    (sub : D ⊆ P) (dc : 2 ≤ D.card) (bare : A p = {z}) (big : v m h ≤ v m z)
    (payP : Early.Guarded v A P) (payQ : Early.Guarded v A Q)
    (low : ∀ i, Home v O t i → value v i P < v i h ∧ value v i Q < v i h) :
    ∃ V, PlainTest v C O p t h P Q V := by
  unfold HomeMixed at bad
  push Not at bad
  obtain ⟨k,tk,c,cp,bid⟩ := bad
  obtain ⟨V,_,test,_,_⟩ := s.plain_test_exact hm tk cp bid pose parts sub dc bare big payP payQ low
  exact ⟨V,test⟩

end TwoLow
end EFXNPlusFive.CommonTopMenu
