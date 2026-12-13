import EFXNPlusFive.CommonRivalReady
import EFXNPlusFive.CommonThreeBills

/-! Supply a high bid without letting a later path in Y masquerade
as part of the X cone. All exterior slots outside the old cone stay put. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W V : I → Finset G} {C P T M J K U D N : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d l : I} {σ τ ρ : Equiv.Perm I}

variable {n : I} {L : G}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem Switch.d_in (turn : R0.Switch V ρ d) : InX v O p t d := by
  refine ⟨?_,?_⟩
  · intro dp
    exact R0.active (turn.pin.symm.trans ((congrArg ρ dp.symm).trans turn.slot))
  intro td
  exact R0.outside ((turn.pose.frozen _ td).symm.trans turn.slot ▸ td)

theorem x_off_three (xr : InX v O p t r) : OffThree p t m r :=
  ⟨⟨xr.1,fun rm => xr.2 (rm.symm ▸ R0.inside)⟩,
    fun rt => xr.2 (rt.symm ▸ (.refl : Home v O t t))⟩

theorem Switch.cone_inside (turn : R0.Switch V ρ d)
    (same : ∀ n, InX v O p t n → W n=V n)
    (keep : ∀ n, OffThree p t m n → value v n (O n) ≤ value v n (W n))
    (path : Walk (OnSide (OffThree p t m) (Arc v W)) d n) (xn : InX v O p t n) :
    Walk (XArrow v O A p t) i n := by
  apply turn.cone
  induction path with
  | refl => exact .refl
  | @tail a' b' _ edge ih =>
    have xa := Switch.no_back R0 turn same keep a' b' edge.1 xn edge.2.2
    exact (ih xa).tail ⟨xa,xn,by rw [Arrow,←same _ xa,←same _ xn];exact edge.2.2⟩

omit R0 [Fintype G] [DecidableEq G] in
theorem z_path (od : OffThree p t m d) (clear : Clear (OnSide (OffThree p t m) (Arc v W)))
    (path : Walk (OnSide (OffThree p t m) (Arc v W)) d n)
    (bid : value v n (W n) ≤ value v n J) :
    ∃ π : Equiv.Perm I, π p = p ∧ π m = m ∧ π t = t ∧ π n = d ∧
      (∀ k, value v k (W k) ≤ value v k (switched W π d J k)) ∧
      (∀ k, π k ≠ k → Walk (OnSide (OffThree p t m) (Arc v W)) d k) := by
  obtain ⟨π,rt⟩ := route clear path
  have front (k) (mv : π k ≠ k) : OffThree p t m k := by
    rcases Relation.ReflTransGen.cases_tail (rt.along k mv).1 with eq|⟨_,_,step⟩
    · exact eq ▸ od
    exact step.2.1
  refine ⟨π,by_contra (fun e => (front p e).1.1 rfl),
    by_contra (fun e => (front m e).1.2 rfl),by_contra (fun e => (front t e).2 rfl),
    rt.endslot,?_,fun i mv => (rt.along i mv).1⟩
  intro k
  by_cases kn : k=n
  · simpa [switched,kn,rt.endslot] using bid
  have kd : π k ≠ d := fun eq => kn (π.injective (eq.trans rt.endslot.symm))
  simp only [switched,ite_eq_right kd]
  rcases rt.loose k kn with eq|ed
  · rw [eq]
  exact le_of_lt ed.2.2

theorem Switch.z_delivery (turn : R0.Switch V ρ d)
    (same : ∀ n, InX v O p t n → W n=V n)
    (keep : ∀ n, OffThree p t m n → value v n (O n) ≤ value v n (W n))
    (clear : Clear (OnSide (OffThree p t m) (Arc v W)))
    (path : Walk (OnSide (OffThree p t m) (Arc v W)) d n)
    (bid : value v n (W n) ≤ value v n J) (T : Finset G) :
    ∃ π : Equiv.Perm I, Delivery v (swapIn W t T) p m d n π J ∧
      (∀ r, InX v O p t r → ¬ Walk (XArrow v O A p t) i r →
        switched (swapIn W t T) π d J r = A r) := by
  have xd := Switch.d_in R0 turn
  have od := R0.x_off_three xd
  obtain ⟨π,fp,fm,ft,last,gain,along⟩ := z_path od clear path bid
  have nt : n ≠ t := fun eq => od.2 (last.symm.trans ((congrArg π eq).trans ft))
  refine ⟨π,⟨fp,fm,last,?_,by rwa [swapIn_off _ nt]⟩,?_⟩
  · intro k _ kn
    by_cases kt : k = t
    · rw [kt,ft]
    have st : π k ≠ t := fun eq => kt (π.injective (eq.trans ft.symm))
    have kd : π k ≠ d := fun eq => kn (π.injective (eq.trans last.symm))
    rw [swapIn_off _ kt,swapIn_off _ st]
    simpa [switched,kd] using gain k
  intro k xk off
  have pin : π k = k := by_contra fun ne =>
    off (Switch.cone_inside R0 turn same keep (along k ne) xk)
  have kd : k ≠ d := fun eq => off (eq.symm ▸ turn.cone d .refl)
  have kt := (R0.x_off_three xk).2
  simp [switched,pin,kd,swapIn_off _ kt,same k xk,turn.stable k off]

end Rivals
#print axioms Rivals.Switch.z_delivery
end
end EFXNPlusFive.CommonTopMenu

