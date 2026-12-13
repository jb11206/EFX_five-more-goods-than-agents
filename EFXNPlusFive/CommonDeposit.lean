import EFXNPlusFive.CommonForkClaim
import EFXNPlusFive.CommonPlainInlet

/-! From a positive exterior alternate demand to a genuine private
singleton at p. The price is established by the actual old floor and
a p-last selector on one ticket; no global order is changed. -/

namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

structure Deposit (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g c e : G) (k : I) (z w : G)
    (A : I → Finset G) (σ : Equiv.Perm I) : Prop
    extends Fork v C rank O p t m h u g c e k where
  zt : z ∈ O t
  pose : Pose v O p t m (Alt O t g z) (O m) A σ
  bare : A p = {w}
  wc : w ∉ C
  quiet : ∀ i, i ≠ p → v i w ≤ value v i (O i)

namespace Fork
variable (F : Fork v C rank O p t m h u g c e k)
include F

theorem mount_at (off : ¬ Home v O t i) (bid : value v i (O i) < value v i P) :
    ∃ τ, Mount v O p (fun j => ¬ Home v O t j) (fun U => U = P) P τ ∧ τ i = p := by
  obtain ⟨τ,rt⟩ := route (show Clear (Arrow v O) from F.trial.clear) (F.origin off)
  refine ⟨τ,⟨rfl,?_,?_⟩,rt.endslot⟩
  · intro j notout
    by_contra moved
    exact off ((not_not.mp notout).trans (rt.along j moved).2)
  intro j
  by_cases ji : j = i
  · right; rwa [ji,seated_at rt.endslot]
  have jp : τ j ≠ p := fun e' => ji (τ.injective (e'.trans rt.endslot.symm))
  rcases rt.loose j ji with st|up
  · exact .inl ⟨st,fun e' => jp (st.trans e')⟩
  exact .inr (by rw [seated_off jp];exact up)

theorem deposit (hz : z ∈ O t)
    (ji : i ≠ p) (bid : value v i (O i) < value v i (Alt O t g z)) :
    ∃ w A σ, Deposit v C rank O p t m h u g c e k z w A σ := by
  let X := fun j => ¬ Home v O t j
  let U := Alt O t g z
  have out : X i := fun ti => (F.alt_home hz i ti).not_gt bid
  have closed (i j) (xj : X j) (path : Walk (Arc v O) i j) : X i :=
    fun ti => xj (ti.trans path)
  obtain ⟨τ,E,ti⟩ := F.mount_at out bid
  obtain ⟨J,σ,D⟩ := choose_mount ⟨U,τ,E⟩
  have eq : J = U := D.ok
  subst J
  have positive : σ p ≠ p := by
    intro stay
    have old (j) (jp : j ≠ p) : seated O p U σ j = O j := by
      have same : σ j = j := by
        by_contra moved
        exact (D.chain F.trial.clear jp moved).1 stay
      rw [seated_off (show σ j ≠ p by rwa [same]),same]
    apply D.forbid E (fun l lp => by rw [old l lp];exact E.gain l)
    exact ⟨i,by rw [old i ji,seated_at ti];exact bid⟩
  have outp := D.stays p F.outside
  have nt : σ p ≠ t := fun eq => outp (eq.symm ▸ (.refl : Home v O t t))
  have nm : σ p ≠ m := fun eq => outp (eq.symm ▸ F.inside)
  obtain ⟨w,wc,eq⟩ := F.paid.bare (σ p) (by simp [positive,nt,nm])
  refine ⟨w,_,σ,F,hz,chosen_to_pose F.toTwoLow D,?_,wc,?_⟩
  · rw [seated_off positive,eq]
  intro j jp
  have pay := D.private_first F.trial.clear F.outside closed (fun _ off => F.origin off) positive j jp
  simpa [eq,value] using pay

end Fork

namespace Deposit
variable (N : Deposit v C rank O p t m h u g c e k z w A σ)
include N

theorem price : value v p (O p) < v p w := by
  have ne : A p ≠ O p := by
    intro eq
    have size := N.pair
    rw [← eq,N.bare,card_singleton] at size
    contradiction
  simpa [N.bare,value] using (N.pose.more p).resolve_left ne

theorem current : ∀ i, v i w ≤ value v i (A i) := by
  intro i
  by_cases ip : i = p
  · rw [ip,N.bare,value,sum_singleton]
  exact (N.quiet i ip).trans (N.pose.rise i)

theorem active : σ p ≠ p := by
  intro eq
  have sz := N.alt_three N.zt
  rw [← N.pose.left eq,N.bare,card_singleton] at sz
  contradiction

theorem original : O (σ p) = {w} := by
  have off := N.pose.frozen.out N.outside
  have nm : σ p ≠ m := fun e' => off (e'.symm ▸ N.inside)
  exact (N.pose.aside N.active nm).symm.trans N.bare

theorem away_slot : σ p ∉ ({p,t,m} : Finset I) := by
  have off := N.pose.frozen.out N.outside
  have nm : σ p ≠ m := fun e' => off (e'.symm ▸ N.inside)
  have nt : σ p ≠ t := fun e' => off (e'.symm ▸ (.refl : Home v O t t))
  simp [N.active,nm,nt]

end Deposit
#print axioms Fork.deposit
end
end EFXNPlusFive.CommonTopMenu
