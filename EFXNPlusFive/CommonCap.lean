import EFXNPlusFive.CommonCapPrice

/-! The large-alternate inequality under the original priority.
Only the indicated g-arm caps are needed; no interior reachability,
subset genericity or auxiliary sponsor is assumed. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem alternate_cap
    (paid_g : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (low_t : ∀ a ∈ O p, value v t {a,g} ≤ value v t (O t))
    (order : rank m < rank p ∨ rank t < rank p)
    (hz : z ∈ O t) (he : e ∈ O p) :
    value v p (Alt O t g z) ≤ value v p {h,e} := by
  apply le_of_not_gt
  intro large
  have count : (Alt O t g z).card = 3 := by
    rw [Alt,card_insert_of_notMem (show g ∉ (O t).erase z from
      fun e' => L.spare.free t (mem_erase.mp e').2),card_erase_of_mem hz,L.triple]
  have area : Alt O t g z ⊆ insert g (O t) := insert_subset_insert g (erase_subset _ _)
  apply Large.blocked (v:=v) (C:=C) (rank:=rank) (O:=O) (p:=p) (t:=t) (m:=m)
    (h:=h) (u:=u) (g:=g) (R:=Alt O t g z) (e:=e)
  refine ⟨L,count,area,mem_insert_self _ _,?_,low_t,order,he,large⟩
  intro i x hx y hy
  rcases mem_insert.mp (area hx) with rfl|xt
  · rcases mem_insert.mp (area hy) with eq|yt
    · rw [eq,insert_eq_of_mem (mem_singleton_self _),value,sum_singleton]
      exact L.paid.paid i _ L.spare.mem
    rw [pair_comm];exact paid_g i _ yt
  rcases mem_insert.mp (area hy) with rfl|yt
  · exact paid_g i _ xt
  exact (mono_value L.trial.nn i (insert_subset xt (singleton_subset_iff.mpr yt))).trans
    (L.tsource i)

end TwoLow

namespace InsideGate
variable (S : InsideGate v C rank O p t m h u g)
include S

theorem t_cheap (ha : a ∈ O p) : value v t {a,g} ≤ value v t (O t) := by
  have cost := S.economy (k:=t) .refl
  have sub : ({a,g} : Finset G) ⊆ insert g (O p) :=
    insert_subset (mem_insert_of_mem ha) (singleton_subset_iff.mpr (mem_insert_self _ _))
  exact (mono_value S.trial.nn t sub).trans
    (le_of_not_gt (fun gt => cost.not_ge (add_le_add ((S.setup.cap t).trans gt.le) (S.setup.cap t))))

theorem p_cap (order : rank m < rank p) (hz : z ∈ O t) (he : e ∈ O p) :
    value v p (Alt O t g z) ≤ value v p {h,e} :=
  S.alternate_cap S.paid_g (fun _ ha => S.t_cheap ha) (.inl order) hz he

end InsideGate
#print axioms TwoLow.alternate_cap
#print axioms InsideGate.p_cap
end
end EFXNPlusFive.CommonTopMenu
