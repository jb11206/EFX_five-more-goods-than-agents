import EFXNPlusFive.CommonBMatch

/-! [1100]–[1115] The opposite b+u exterior case. A competing t-only
arm request supplies a private witness. The two initial paths force
the real escrow price, and the detached two-colour selector then closes. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}

namespace BStarts
variable (D : BStarts v C rank O p t m h u g a b i j r s x y)
include D

theorem large_y (hz : z ∈ O t) : value v m {h,z} < v m y := by
  obtain ⟨σ,px,ty,mm,rest⟩ := D.current hz
  apply lt_of_not_ge
  intro dear
  have rise (l : I) (lm : l ≠ m) :
      value v l (O l) ≤ value v l (BTrip O p t m h u g a b z σ l) := by
    by_cases lp : l = p
    · rw [lp,px]; simpa only [value,sum_singleton] using D.xp.le
    by_cases lt : l = t
    · rw [lt,ty]; simpa only [value,sum_singleton] using D.yt.le
    exact rest l (by simp [lp,lt,lm])
  apply D.no_price hz σ _ ty
  · intro l
    by_cases lm : l = m
    · rw [lm,mm];exact dear
    by_cases lt : l = t
    · rw [lt,ty];simp [value]
    exact (D.payy l lt).trans (rise l lm)
  intro l
  by_cases lm : l = m
  · rw [lm,mm];exact atom_le D.trial.nn m (by simp)
  exact (D.paid.paid _ _ D.highest.label).trans (rise l lm)

theorem high_y : v m h ≤ v m y := by
  obtain ⟨z,hz,_⟩ := D.alternate_buyer
  exact (atom_le D.trial.nn m (mem_insert_self h {z})).trans (D.large_y hz).le

theorem large_x : v m y < v m x := by
  apply lt_of_not_ge
  intro cheap
  obtain ⟨z,hz,l,bid⟩ := D.alternate_buyer
  obtain ⟨σ,px,ty,mm,rest⟩ := D.current hz
  let τ := (Equiv.swap t m).trans σ
  have swap (k : I) : BTrip O p t m h u g a b z τ k =
      BTrip O p t m h u g a b z σ (Equiv.swap t m k) := rfl
  have np := (distinct D.paid).1
  have pm := (distinct D.paid).2.1
  have xp : BTrip O p t m h u g a b z τ p = {x} := by
    rw [swap,Equiv.swap_apply_of_ne_of_ne np pm,px]
  have ym : BTrip O p t m h u g a b z τ m = {y} := by
    rw [swap,Equiv.swap_apply_right,ty]
  have rise (k : I) (km : k ≠ m) :
      value v k (O k) ≤ value v k (BTrip O p t m h u g a b z τ k) := by
    by_cases kp : k = p
    · rw [kp,xp];simpa only [value,sum_singleton] using D.xp.le
    by_cases kt : k = t
    · rw [kt,swap,Equiv.swap_apply_left,mm];exact D.wins hz bid
    rw [swap,Equiv.swap_apply_of_ne_of_ne kt km]
    exact rest _ (by simp [kp,kt,km])
  apply D.no_price hz τ _ xp
  · intro k
    by_cases km : k = m
    · rw [km,ym];simpa only [value,sum_singleton] using cheap
    by_cases kp : k = p
    · rw [kp,xp];simp [value]
    exact (D.payx k kp).trans (rise k km)
  intro k
  by_cases km : k = m
  · rw [km,ym];simpa only [value,sum_singleton] using D.high_y
  exact (D.paid.paid _ _ D.highest.label).trans (rise k km)

theorem backing (hz : z ∈ O t) :
    value v p (Alt O t g z) ≤ value v p (O p) := by
  apply le_of_not_gt
  intro bid
  obtain ⟨σ,_,F⟩ := D.routes
  have cost := D.owns hz bid ((D.large_y hz).trans D.large_x).le
  have paym : BFunds v O t h g m (v m x) := by
    refine ⟨cost.1,Heads.raise (self_heads D.trial.nn m (O t))
        ((mono_value D.trial.nn m (subset_insert g (O t))).trans cost.2),
      fun q _ => Heads.raise (self_heads D.trial.nn m _) ?_⟩
    exact (mono_value D.trial.nn m (insert_subset_insert g (erase_subset q (O t)))).trans cost.2
  have pt := (distinct D.paid).1
  have ty := atom_le D.trial.nn t (mem_insert_self y {z})
  apply Swing.close5 (J:={b,u}) (K:={h,a}) (P:=Alt O t g z) (T:={y,z}) (M:={x})
    D.trial (D.bare D.side) D.sx D.free_s D.sr D.sy _ _ σ
  · have pay := F.bills (P:=Alt O t g z) (T:={y,z}) (M:={x}) D.paid
        (test:=fun k w => BFunds v O t h g k w ∧ v k y ≤ w)
        ⟨D.budget bid.le,(D.payy p pt).trans bid.le⟩
        ⟨D.budget (D.yt.le.trans ty),ty⟩
        (by simpa only [value,sum_singleton] using And.intro paym D.large_x.le)
        (fun k hk => ⟨D.budget (F.gain k hk),
          (D.payy k fun e => hk (by simp [e])).trans (F.gain k hk)⟩)
    intro k
    obtain ⟨fund,py⟩ := pay k
    exact ⟨fund.alt z hz,
      pair_heads D.trial.nn py ((D.highest.best _ _ (D.tcore hz)).trans fund.high),
      bare_heads ((D.trial.nn _ _).trans fund.high),D.central fund.high (D.pcore D.bp) D.ucore,
      D.central fund.high D.highest.label (D.pcore D.ap)⟩
  · intro d hd
    simp only [mem_insert,D.pad_parts.cover d,D.top_pair D.ap D.bp D.ab,mem_singleton,
      mem_erase,Alt] at hd ⊢
    grind only
  · rw [D.three hz,card_singleton]
    have e₁ := cost_two y z
    have e₂ := cost_two b u
    have e₃ := cost_two h a
    omega

theorem escrow : Escrow v C rank O p t m h u g r x :=
  ⟨D.toBPort,D.side,D.sx,D.payx,D.xp,fun _ hz => ((D.large_y hz).trans D.large_x).le,
    fun _ hz => D.backing hz⟩

theorem excluded : False :=
  D.escrow.block D.outer D.ri (.inl ⟨b,D.bp,rfl⟩) D.ask

end BStarts

theorem TwoLow.opposite_out (L : TwoLow v C rank O p t m h u g)
    (inside : Home v O t m) (mix : HomeMixed v O p t u)
    (paid_g : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (tj : Home v O t j) (notp : ¬ Home v O p j) (notm : ¬ Home v O m j)
    (want : value v j (O j) < value v j {a,g}) (ip : i ≠ p) :
    value v i {b,u} ≤ value v i (O i) := by
  apply le_of_not_gt
  intro ask
  obtain ⟨_,_,_,_,D⟩ := L.starts inside mix paid_g ha hb ab tj notp notm want ip ask
  exact D.excluded

#print axioms TwoLow.opposite_out
end
end EFXNPlusFive.CommonTopMenu

