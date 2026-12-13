import EFXNPlusFive.CommonDeposit

/-! An outside remount and an inside request occupy disjoint sets of
rows. The private singleton cannot be affordable at m with either pad;
otherwise it is a paid bare label of an actual three-packet map. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

namespace Fork
variable (F : Fork v C rank O p t m h u g c e k)
include F

theorem recapture (D : Pose v O p t m P (O m) A σ) (sub : P ⊆ J)
    (buy : value v k (O k) ≤ value v k Q) (H : Finset G) :
    ∃ ρ : Equiv.Perm I, ρ m = m ∧ ρ k = t ∧ ρ p = σ p ∧
      ∀ i, i ≠ m → value v i (A i) ≤ value v i (board O p t m J Q H (ρ i)) := by
  obtain ⟨τ,rt⟩ := route (show Clear (Arrow v O) from F.trial.clear) F.home
  obtain ⟨pt,pm,tm⟩ := distinct F.paid
  have fm : τ m = m := by by_contra n;exact F.avoid (rt.along _ n).2
  have fp := fix_source rt F.psource pt.symm
  refine ⟨τ.trans σ,by simp [fm,D.frozen _ F.inside],by simp [rt.endslot,D.frozen.hole],
    by simp [fp],?_⟩
  intro i im
  change value v i (A i) ≤ value v i (board O p t m J Q H (σ (τ i)))
  by_cases ik : i = k
  · rw [ik,D.home _ F.home,rt.endslot,D.frozen.hole]
    simpa [board,pt.symm] using buy
  have nm : σ (τ i) ≠ m :=
    fun e' => im (τ.injective ((σ.injective (e'.trans (D.frozen _ F.inside).symm)).trans fm.symm))
  have nt : σ (τ i) ≠ t :=
    fun e' => ik (τ.injective ((σ.injective (e'.trans D.frozen.hole.symm)).trans rt.endslot.symm))
  have more : value v i (A i) ≤ value v i (A (τ i)) := by
    by_cases eq : τ i = i
    · rw [eq]
    have edge := (rt.loose _ ik).resolve_left eq
    have ti : Home v O t i := (rt.along i eq).1
    rw [D.home _ ti,D.home _ (ti.tail edge)]
    exact le_of_lt edge
  apply more.trans
  apply mono_value F.trial.nn
  by_cases ip : σ (τ i) = p
  · rw [D.left ip]
    simpa [board,ip] using sub
  rw [D.aside ip nm]
  simp [board,ip,nt,nm]

omit F [Fintype I] [Fintype G] [DecidableEq I] in
theorem zquad (g : G) (hz : z ∈ O t) : insert g (O t) = insert z (Alt O t g z) := by
  rw [Alt,insert_comm z,insert_erase hz]

theorem spent (hz : z ∈ O t) : Parts C (Alt O t g z) {c,u} {z,h,e} := by
  have stock := F.quad.reverse
  rw [zquad g hz] at stock
  exact (stock.release (by simp [Alt,F.distinct_tg hz])).shift

theorem hz_ne (hz : z ∈ O t) : h ≠ z :=
  fun eq => (distinct F.paid).2.2 (F.paid.unique _ _ _ hz (eq ▸ F.toTwoLow.at_m))

theorem price_pool (hz : z ∈ O t) (i : I) :
    value v i (insert g (O t)) = v i z + value v i (Alt O t g z) := by
  rw [zquad g hz,value,sum_insert (show z ∉ Alt O t g z by simp [Alt,F.distinct_tg hz])]
  rfl

end Fork

namespace Deposit
variable (N : Deposit v C rank O p t m h u g c e k z w A σ)
include N

theorem dear (qx : q = e ∨ q = z) : value v m {h,q} < v m w := by
  have hq : h ≠ q := by
    rcases qx with rfl|rfl
    · exact N.he
    exact N.hz_ne N.zt
  have qc : q ∈ C := by
    rcases qx with rfl|rfl
    · exact N.pc N.ep
    exact N.tc N.zt
  have sub : ({h,q} : Finset G) ⊆ {z,h,e} := by
    rcases qx with rfl|rfl <;> simp [subset_iff]
  have patch := (N.spent N.zt).trim (by rw [N.alt_three N.zt];decide)
    (card_pair N.cu).ge (card_pair hq).ge sub
  obtain ⟨ρ,fm,_,_,gain⟩ := N.recapture N.pose (Subset.refl _) N.offer.le {h,q}
  let Y := fun i => board O p t m (Alt O t g z) {c,u} {h,q} (ρ i)
  have ym : Y m = {h,q} := by
    simp [Y,board,fm,(distinct N.paid).2.1.symm,(distinct N.paid).2.2.symm]
  have pay (i : I) : v i h ≤ value v i (Y i) ∧
      Buys v (Alt O t g z) {c,u} {h,q} i (value v i (Y i)) := by
    have high : v i h ≤ value v i (Y i) := by
      by_cases im : i = m
      · rw [im,ym];exact atom_le N.trial.nn _ (by simp)
      exact (N.setup.cap i).trans ((N.pose.rise i).trans (gain _ im))
    refine ⟨high,?_,Heads.raise (N.at_high (N.pc N.cp) N.uc _) high,
      Heads.raise (N.at_high N.toTwoLow.h_core qc _) high⟩
    by_cases im : i = m
    · subst i
      exact heads_of_ge N.trial.nn ((N.low N.zt N.pose N.inside).1.le.trans high)
    exact Heads.raise (N.alt_heads N.zt i) ((N.pose.rise i).trans (gain _ im))
  obtain ⟨_,paid⟩ := patch.paid_board N.trial.nn N.paid N.highest ρ pay
  apply lt_of_not_ge
  intro cheap
  apply N.bare_free paid N.wc
  intro i
  change v i w ≤ value v i (Y i)
  by_cases im : i = m
  · rwa [im,ym]
  exact (N.current i).trans (gain _ im)

theorem mh : v m h ≤ v m w := (N.hpay m).trans (N.dear (.inl rfl)).le
theorem mquad : value v m (insert g (O t)) ≤ v m w := by
  rw [N.price_pool N.zt,add_comm]
  apply le_trans _ (N.dear (.inr rfl)).le
  rw [pair_price _ _ (N.hz_ne N.zt)]
  exact add_le_add (N.low N.zt N.pose N.inside).1.le le_rfl

end Deposit
#print axioms Deposit.dear
#print axioms Deposit.mquad
end
end EFXNPlusFive.CommonTopMenu
