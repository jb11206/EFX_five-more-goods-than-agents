import EFXNPlusFive.CommonTOnlyRegion

/-! Closing the actual three terminals once their conditional layout has
been selected. A single t-only hole is handled without pricing the
private singleton at its old owner. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C N : Finset G}
  {p t m d : I} {rank : I → ℕ} {h u g : G}

theorem TwoLow.t_only_finish (s : TwoLow v C rank O p t m h u g)
    (σ : Equiv.Perm I)
    (parts : Parts C N (O t) (O m))
    (dz : TOnly v O p t m d) (dp : σ d = p)
    (pay : ∀ i, i ≠ d → Can v h (O t) (board O p t m N (O t) (O m) ∘ σ) d i i)
    (only : ∀ i, TOnly v O p t m i → σ i ≠ t ∧ σ i ≠ m)
    (old : ∀ j z, TOnly v O p t m j → σ j ≠ p → σ j ≠ t → σ j ≠ m →
      O (σ j) = {z} → ∃ i, TOnly v O p t m i ∧ O i = {z})
    (reaches : ∃ i, TOnly v O p t m i ∧ v i h ≤ value v i N ∧
      Heads v i (O t) (value v i N)) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  classical
  let A := board O p t m N (O t) (O m) ∘ σ
  have atd : A d = N := by simp [A,board,dp]
  obtain ⟨_,unique⟩ := board_real s.paid parts
  have stock (j : I) (jz : TOnly v O p t m j) (ne : j ≠ d) :
      ∃ z, z ∉ C ∧ A j = {z} ∧ ∃ i, TOnly v O p t m i ∧ O i = {z} := by
    have np : σ j ≠ p := fun atp => ne (σ.injective (atp.trans dp.symm))
    obtain ⟨nt,nm⟩ := only j jz
    have eq : A j = O (σ j) := by simp [A,board,np,nt,nm]
    obtain ⟨z,zc,ze⟩ := s.paid.bare (σ j) (by simp [np,nt,nm])
    exact ⟨z,zc,eq.trans ze,old j z jz np nt nm ze⟩
  have core (i : I) (iz : TOnly v O p t m i) (sub : A i ⊆ C) : i = d := by
    by_contra ne
    obtain ⟨z,zc,hz,_⟩ := stock i iz ne
    exact zc (sub (by simp [hz]))
  have src (j : I) (jz : TOnly v O p t m j) (sub : ¬ A j ⊆ C) :
      ∃ i z, TOnly v O p t m i ∧ z ∈ A j ∧ z ∉ C ∧ O i = {z} := by
    have ne : j ≠ d := by
      rintro rfl
      exact sub (atd.symm ▸ (fun x hx => (parts.cover x).2 (Or.inl hx)))
    obtain ⟨z,zc,ze,i,iz,oldie⟩ := stock j jz ne
    exact ⟨i,z,iz,by simp [ze],zc,oldie⟩
  obtain ⟨τ,_,fund⟩ := s.t_only_fill (A := A) dz pay
    (fun i j _ _ x hi hj => σ.injective (unique _ _ x hi hj)) core src (by
      obtain ⟨i,iz,price,heads⟩ := reaches
      exact ⟨i,iz,by rw [Can,atd]; exact ⟨price,heads,self_heads s.trial.nn i N⟩⟩)
  apply board_finish s.trial.nn s.paid parts (τ.trans σ)
  intro i
  obtain ⟨base,ht,hn⟩ := fund i
  rw [atd] at hn
  have uc := (s.paid.active m (by simp)).2 (by rw [s.topPair]; simp : u ∈ O m)
  have hm : Heads v i (O m) (v i h) := by
    rw [s.topPair]
    exact pair_heads s.trial.nn le_rfl (s.highest.best i u uc)
  exact ⟨hn,ht,Heads.raise hm base⟩

#print axioms TwoLow.t_only_finish
end EFXNPlusFive.CommonTopMenu
