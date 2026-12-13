import EFXNPlusFive.CommonPlainCentre
import EFXNPlusFive.CommonTopHighP

/-! At a pair/quartet stop the weaker exterior remount need only
pay h and the quartet heads. It cannot leave the mixed buyer's
arm in the pair. No old-floor claim is made after this remount. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

theorem Parts.cross_two (parts : Parts C {c,x} Q {h,u}) (hu : h ≠ u) (cx : c ≠ x) :
    Parts C {h,x} Q {c,u} := by
  have nc := parts.pt c (by simp)
  have nx := parts.pt x (by simp)
  have hc : h ≠ c := fun e => parts.ph c (by simp) (by rw [← e];simp)
  have xu : x ≠ u := fun e => parts.ph x (by simp) (by rw [e];simp)
  refine ⟨?_,?_,?_,?_⟩
  · intro y
    rw [parts.cover]
    simp only [mem_insert,mem_singleton]
    tauto
  · intro y hy
    rcases mem_insert.mp hy with rfl|mem
    · exact fun yq => parts.th y yq (by simp)
    exact (mem_singleton.mp mem).symm ▸ nx
  · intro y hy
    rcases mem_insert.mp hy with rfl|mem
    · simp [hc,hu]
    rw [mem_singleton.mp mem]
    simp [cx.symm,xu]
  intro y yq hy
  rcases mem_insert.mp hy with rfl|mem
  · exact nc yq
  exact parts.th y yq (by rw [mem_singleton.mp mem];simp)

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_handback (hm : Home v O t m)
    (tk : Home v O t k) (cp : c ∈ O p) (bid : value v k (O k) < value v k {c,u})
    (d : PlainPair v C O p t m (fun A => A p = {z}) P Q A σ)
    (big : v m h ≤ v m z) (guard : Early.Guarded v A Q)
    (low : ∀ i, Home v O t i → value v i P < v i h ∧ value v i Q < v i h)
    (qcheap : value v p Q < v p h) : c ∉ P := by
  intro own
  obtain ⟨x,cx,eq⟩ := split_pair d.pair own
  subst P
  let base := s.inside_setup hm
  obtain ⟨pt,pm,tm⟩ := distinct s.paid
  have pk : p ≠ k := fun e => pt (s.psource.no_entry (e.symm ▸ tk)).symm
  have paid := base.guard_pair d.parts.swap.core_middle d.pair d.pose.rise
  obtain ⟨V,ρ,test,shape,mix⟩ := s.plain_test_exact hm tk cp bid d.pose d.parts
    (Subset.refl _) d.pair.ge d.keep big paid guard low
  obtain ⟨X,search,j,hj,take⟩ := s.plain_test_reach hm test d.parts d.pair d.seed
  obtain ⟨π,endp,buy,pin⟩ := search.paths j hj
  have kp : π k = k := pin k (fun h => search.region _ h tk)
  have rj : ρ j = p := by
    have eq : board O p t m {c,x} Q (O m) (ρ j) = {c,x} := by
      rw [shape,Function.comp_apply] at take
      exact take
    exact (board_real s.paid d.parts).2 (ρ j) p c (by rw [eq];simp) (by simp [board])
  let δ := π.trans ρ
  have endP : δ p = p := by simp [δ,endp,rj]
  have endK : δ k = m := by simp [δ,kp,mix]
  have old : Parts C {c,x} Q {h,u} := by rw [← s.topPair]; exact d.parts
  have next := old.cross_two s.hu cx
  have um : u ∈ O m := by rw [s.topPair];simp
  have cu : c ≠ u := fun e => pm (s.paid.unique _ _ c cp (e.symm ▸ um))
  have hnx : h ≠ x := fun e => old.ph x (by simp) (by rw [← e];simp)
  have safeP := base.pair_heads_at next.swap.core_middle (card_pair hnx)
  have safeM := base.pair_heads_at next.core_right (card_pair cu)
  let F := board O p t m {h,x} Q {c,u}
  apply s.trial.no
  apply board_finish s.trial.nn s.paid next δ
  intro i
  have costs : v i h ≤ value v i (F (δ i)) ∧ Heads v i Q (value v i (F (δ i))) := by
    by_cases ip : i = p
    · subst i
      have cap : v p h ≤ value v p (F (δ p)) := by
        rw [endP]
        exact CommonTopRepair.atom_le s.trial.nn p (by simp [F,board])
      exact ⟨cap,heads_of_ge s.trial.nn (qcheap.le.trans cap)⟩
    by_cases ik : i = k
    · subst i
      have cap : v k h ≤ value v k (F (δ k)) := by
        rw [endK]
        simpa [F,board,pm.symm,tm.symm] using (base.cap k).trans bid.le
      exact ⟨cap,heads_of_ge s.trial.nn ((low k tk).2.le.trans cap)⟩
    have np : δ i ≠ p := fun e => ip (δ.injective (e.trans endP.symm))
    have nm : δ i ≠ m := fun e => ik (δ.injective (e.trans endK.symm))
    have same : F (δ i) = V (π i) := by
      rw [shape,Function.comp_apply]
      change F (δ i) = board O p t m {c,x} Q (O m) (δ i)
      simp [F,board,np,nm]
    have price := buy i ip
    unfold Can at price
    rw [test.pool] at price
    rw [same]
    exact ⟨price.1,price.2.2⟩
  exact ⟨Heads.raise (safeP i) costs.1,costs.2,Heads.raise (safeM i) costs.1⟩

end TwoLow
end EFXNPlusFive.CommonTopMenu
