import EFXNPlusFive.CommonRivalFinale
import EFXNPlusFive.CommonRivalDelivery
import EFXNPlusFive.CommonDepositNone

/-! Return to the unshifted board with a genuine old Y label padded.
The additional threshold includes the full singleton value at each
row, including the comparison centre. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W V : I → Finset G} {C P T M J K U D N : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d l : I} {σ τ ρ : Equiv.Perm I}

variable {α : G} {n : I}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem ordinary_A : Regular v (fun i => v i h) D {a,u} :=
  .inr (.inr ⟨a,u,rfl,fun i => R0.highest.best i a (R0.pc R0.ap),
    fun i => R0.highest.best i u R0.uc⟩)

theorem Switch.padded (turn : R0.Switch V ρ d)
    (ta : value v t (O t) ≤ value v t {a,u})
    (src : InsideY v O t m s) (bare : V s = {α})
    (qs : ∀ i, OffThree p t m i → v i α ≤ value v i (V i))
    (old : ∀ i, ¬ Home v O t i → v i α ≤ value v i (O i))
    (sm : v m α ≤ v m w) (st : v t α ≤ value v t {a,u})
    (sp : v p α ≤ max (value v p {h,z}) (value v p {b,x,g})) : False := by
  let R := Switch.z_rack R0 turn
  let F : Finset G := {w,a,u,h,z}
  let L := fun i => max (v i h) (v i α)
  let W := swapIn V s (insert y (V s))
  have eq : ({w,a,u,h,z,y} : Finset G) = insert y F := by
    ext f; simp only [F,mem_insert,mem_singleton];tauto
  have fy : y ∉ F := by
    have ny := R0.mixed_parts.ph y
    have yw : y ≠ w := fun e => R0.wc (e ▸ R0.tc R0.yt)
    have ya : y ≠ a := (R0.distinct_pt R0.ap R0.yt).symm
    have yu : y ≠ u := fun e => ny (by simp [e]) (by simp)
    simp [F,yw,ya,yu,(R0.hz_ne R0.yt).symm,R0.zy.symm]
  have stock : Wake.Stock p t m F W :=
    (Wake.owner R).pad (R0.y_off src) (by simp) eq fy
  have part : Parts F {h,z} {w} {a,u} := by
    have sub : ({h,z} : Finset G) ⊆ {h,z,y} := by simp
    have base := R0.mixed_parts.reverse
    exact ⟨fun k => by simp only [F,mem_insert,mem_singleton];tauto,
      fun k hk => base.pt k (sub hk),fun k hk => base.ph k (sub hk),base.th⟩
  have more (i) : value v i (V i) ≤ value v i (W i) := by
    by_cases is' : i=s
    · rw [is',show W s = insert y (V s) from swapIn_self ..]
      exact mono_value R0.trial.nn _ (subset_insert _ _)
    rw [show W i = V i from swapIn_off _ is']
  have lower (i : I) (c : ℝ) (pay : Pays v L {b,x,g} i c) :
      Pays v (fun i => v i h) {b,x,g} i c := ⟨(le_max_left _ _).trans pay.1,pay.2⟩
  have lift (i : I) (c : ℝ) (pay : Pays v (fun i => v i h) {b,x,g} i c) (aa : v i α ≤ c) :
      Pays v L {b,x,g} i c := ⟨max_le pay.1 aa,pay.2⟩
  have high (i : I) (c : ℝ) (pay : Pays v L {b,x,g} i c) : Heads v i {h,z} c :=
    pair_heads R0.trial.nn (lower _ _ pay).1
      ((R0.highest.best i z (R0.tc R0.zt)).trans (lower _ _ pay).1)
  have arena : Wake.Arena v L {b,x,g} (board W p t m {h,z} {a,u} {w}) p := by
    apply stock.arena part
    · exact fun i _ pay => bare_heads ((R0.trial.nn i h).trans (lower _ _ pay).1)
    · exact fun i _ pay => Wake.normal R0.trial.nn R0.ordinary_A (lower _ _ pay)
    · intro i c pay k hk
      by_cases ks : k=s
      · rw [ks,show W s = insert y (V s) from swapIn_self ..,bare]
        exact pair_heads R0.trial.nn
          ((R0.highest.best i y (R0.tc R0.yt)).trans (lower _ _ pay).1)
          ((le_max_right ..).trans pay.1)
      rw [show W k = V k from swapIn_off _ ks]
      exact Wake.normal R0.trial.nn (R.shape k hk.1 hk.2) (lower _ _ pay)
    · rw [value,sum_singleton]
      have pay := lift _ _ R0.j_pay_m sm
      exact ⟨pay,high _ _ pay⟩
    · have pay := lift _ _ ((R0.j_pay_at t).mono ta) st
      exact ⟨pay,high _ _ pay⟩
    intro i oi
    have pay := (lift _ _ (R.paid i oi.1 oi.2) (qs _ oi)).mono (more i)
    exact ⟨pay,high _ _ pay⟩
  have same (i) (xi : InX v O p t i) : W i = V i :=
    swapIn_off _ (fun eq => xi.2 (eq.symm ▸ src.1))
  apply Switch.exterior R0 turn (fun n on' => max_le (R0.setup.cap n) (old _ on'))
    same arena _ (.inr (Subset.refl _)) (max_le _ sp)
  · exact insert_subset R0.highest.label (singleton_subset_iff.mpr (R0.tc R0.zt))
  exact (atom_le R0.trial.nn _ (mem_insert_self h {z})).trans (le_max_left ..)

end Rivals
#print axioms Rivals.Switch.padded
end
end EFXNPlusFive.CommonTopMenu

