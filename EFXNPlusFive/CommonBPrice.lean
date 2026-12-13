import EFXNPlusFive.CommonBOffer

/-! The detached label and the row-wise bill for all T+g pairs.
The estimate at m buys T+g itself, by one originally disputed alternate. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


structure BFunds (v : I → G → ℝ) (O : I → Finset G) (t : I) (h g : G)
    (i : I) (w : ℝ) : Prop where
  high : v i h ≤ w
  oldT : Heads v i (O t) w
  alt : ∀ z ∈ O t, Heads v i (Alt O t g z) w

structure Escrow (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g : G) (r : I) (x : G) : Prop
    extends BPort v C rank O p t m h u g where
  side : BankSide v O p t r
  label : O r = {x}
  privatePay : ∀ i, i ≠ p → v i x ≤ value v i (O i)
  sought : value v p (O p) < v p x
  large : ∀ z ∈ O t, value v m {h,z} ≤ v m x
  backs : ∀ z ∈ O t, value v p (Alt O t g z) ≤ value v p (O p)

namespace BPort
variable (S : BPort v C rank O p t m h u g) {l : ℝ}
include S

theorem pcore (ha : a ∈ O p) : a ∈ C := (S.paid.active p (by simp)).2 ha
theorem tcore (hz : z ∈ O t) : z ∈ C := (S.paid.active t (by simp)).2 hz
theorem ucore : u ∈ C := (S.paid.active m (by simp)).2 S.toTwoLow.at_u

theorem budget (old : value v i (O i) ≤ l) : BFunds v O t h g i l :=
  ⟨(S.paid.paid i h S.highest.label).trans old,
    Heads.raise (S.paid.efx i t) old,
    fun _ hz => Heads.raise (S.alternate_guard S.paid_g hz i) old⟩

theorem central (pay : v i h ≤ l) (ha : a ∈ C) (hb : b ∈ C) :
    Heads v i {a,b} l :=
  pair_heads S.trial.nn ((S.highest.best i _ ha).trans pay) ((S.highest.best i _ hb).trans pay)

theorem top_pair (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b) :
    O p = {a,b} := by
  exact (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    (by rw [S.pair,card_pair ab])).symm

theorem partner (ha : a ∈ O p) : ∃ b ∈ O p, a ≠ b ∧ O p = {a,b} := by
  have pos : ((O p).erase a).card = 1 := by rw [card_erase_of_mem ha,S.pair]
  obtain ⟨b,hb⟩ := card_eq_one.mp pos
  obtain ⟨ba,bp⟩ := mem_erase.mp (show b ∈ (O p).erase a by rw [hb];simp)
  exact ⟨b,bp,ba.symm,S.top_pair ha bp ba.symm⟩

theorem hp_wins (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b) :
    value v p (O p) ≤ value v p {h,b} := by
  have diff : h ≠ b := fun e => (distinct S.paid).2.1
    (S.paid.unique p m h (e.symm ▸ hb) S.toTwoLow.at_m)
  rw [S.top_pair ha hb ab]
  exact major_pair S.trial.nn diff (S.highest.best p a (S.pcore ha))

theorem ethree : (insert u (O p)).card = 3 := by
  have hp : u ∉ O p := fun e => (distinct S.paid).2.1
    (S.paid.unique p m u e S.toTwoLow.at_u)
  rw [card_insert_of_notMem hp,S.pair]

theorem full_cost (hz : z ∈ O t) (i : I) :
    value v i (insert g (O t)) = v i z + value v i (Alt O t g z) := by
  have gz : g ≠ z := fun e => S.toTwoLow.spare.free t (e.symm ▸ hz)
  have zf : z ∉ Alt O t g z := by simp [Alt,gz.symm]
  rw [show insert g (O t) = insert z (Alt O t g z) by
        rw [Alt,insert_comm z,insert_erase hz],value,sum_insert zf]
  rfl

theorem wins (hz : z ∈ O t) (bid : value v i (O i) < value v i (Alt O t g z)) :
    value v t (O t) ≤ value v t {h,z} := by
  apply (mono_value S.trial.nn t (subset_insert g (O t))).trans
  rw [S.full_cost hz,add_comm,pair_price _ _ (S.not_top hz)]
  exact add_le_add_left (S.low z hz i bid t .refl).le _

theorem owns (hz : z ∈ O t) (bid : value v i (O i) < value v i (Alt O t g z))
    (limit : value v m {h,z} ≤ l) :
    v m h ≤ l ∧ value v m (insert g (O t)) ≤ l := by
  refine ⟨(atom_le S.trial.nn m (mem_insert_self h {z})).trans limit,?_⟩
  apply le_trans _ limit
  rw [S.full_cost hz,add_comm,pair_price _ _ (S.not_top hz)]
  exact add_le_add_left (S.low z hz i bid m S.inside).le _

end BPort

namespace Escrow
variable (E : Escrow v C rank O p t m h u g r x) {l : ℝ}
include E

theorem ample (pay : v m x ≤ l) :
    v m h ≤ l ∧ value v m (insert g (O t)) ≤ l := by
  obtain ⟨z,hz,i,bid⟩ := E.alternate_buyer
  exact E.owns hz bid ((E.large _ hz).trans pay)

theorem fund (pay : v m x ≤ l) : BFunds v O t h g m l := by
  obtain ⟨top,full⟩ := E.ample pay
  refine ⟨top,Heads.raise (self_heads E.trial.nn m _) ((mono_value E.trial.nn m (subset_insert g (O t))).trans full),
    fun z _ => Heads.raise (self_heads E.trial.nn m _) ?_⟩
  exact (mono_value E.trial.nn m (insert_subset_insert g (erase_subset z (O t)))).trans full

omit E [Fintype I] [Fintype G] in
theorem active (F : Posted v O p t r u g J σ) :
    ∃ i, value v i (O i) < value v i J :=
  ⟨σ.symm r,F.buyer (σ.apply_symm_apply r)⟩

end Escrow
#print axioms Escrow.fund
end
end EFXNPlusFive.CommonTopMenu

