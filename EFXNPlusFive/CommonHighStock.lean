import EFXNPlusFive.CommonSplice

/-! Actual receipt labels before H_g and the elementary mixed/pad
partition, valid for both a pair and a triple J. -/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C J K : Finset G} {O A B : I → Finset G}
  {h u g a b x y z : G} {p t m k i j r : I} {rank : I → ℕ} {σ τ : Equiv.Perm I}

namespace Supply
variable (s : Supply v C rank O p t m k h u g a b J B τ r z A)
include s

theorem pa : a ∈ O p := by simp [s.arms]
theorem pb : b ∈ O p := by simp [s.arms]
theorem at_u : u ∈ O m := by simp [s.topPair]
theorem au : a ≠ u := fun e => (distinct s.toFrame.paid).2.1
  (s.toFrame.paid.unique p m u (e ▸ s.pa) s.at_u)

theorem mixed : Parts C {a,u} (insert b (O t)) {h,g} := by
  have base := s.arm_parts s.arms
  have atA : a ∈ ({a,g} : Finset G) := by simp
  have atG : g ∈ ({a,g} : Finset G) := by simp
  have ah : a ≠ h := fun eq => base.ph a atA (eq.symm ▸ s.at_m)
  have ug : u ≠ g := fun eq => s.spare.free m (eq ▸ s.at_u)
  refine ⟨?_,?_,?_,?_⟩
  · intro y
    rw [base.cover,s.topPair]
    simp only [mem_insert,mem_singleton]
    tauto
  · intro y hy
    rcases mem_insert.mp hy with e|e
    · rw [e]; exact base.pt _ atA
    rw [mem_singleton.mp e]
    exact fun yes => base.th u yes s.at_u
  · intro y hy
    rcases mem_insert.mp hy with e|e
    · simp [e,ah,s.ag s.pa]
    simp [mem_singleton.mp e,s.hu.symm,ug]
  intro y hy hm
  rcases mem_insert.mp hm with e|e
  · exact base.th y hy (e.symm ▸ s.at_m)
  exact base.pt y ((mem_singleton.mp e).symm ▸ atG) hy

theorem upper : J.card ≤ 3 := by
  have hn := card_lt_card s.sub
  rw [card_insert_of_notMem (s.off s.pb),s.triple] at hn
  omega

theorem stock (xt : x ∈ insert b (O t)) (xj : x ∉ J) (sub : K ⊆ J) (kc : 2 ≤ K.card) :
    Stock C {a,u} K {h,g} x :=
  stock_of_parts s.mixed s.setup.eight (card_pair s.au).ge (card_pair s.hg).ge
    (Finset.ssubset_of_subset_of_ssubset sub s.sub) kc xt (fun yes => xj (sub yes))

theorem origin (out : ¬ Home v O p i) (off : τ i ≠ t) :
    ¬ Home v O p (τ i) ∧ B i = O (τ i) ∧ ∃ q, q ∉ C ∧ O (τ i) = {q} := by
  have away := s.before.frozen.out out
  have np : τ i ≠ p := fun eq => away (eq.symm ▸ (.refl : Home v O p p))
  have nm : τ i ≠ m := fun eq => away (eq.symm ▸ s.inside)
  exact ⟨away,s.before.aside off nm,s.toFrame.paid.bare (τ i) (by simp [np,off,nm])⟩

theorem prior_label : ¬ Home v O p (τ r) ∧ O (τ r) = {z} ∧
    ∀ i, v i z ≤ value v i (B i) := by
  obtain ⟨nt,_,funds⟩ := s.setup.source_pure s.before s.source s.width s.held
  obtain ⟨out,prev,_⟩ := s.origin s.source.1 nt
  exact ⟨out,prev.symm.trans s.held,funds⟩

theorem owners {q : G} (out : ¬ Home v O p i) (off : τ i ≠ t)
    (eq : O (τ i) = {q}) (inF : q ∈ K) :
    HasBare v O p C O K ∧ HasBare v O p C B K := by
  obtain ⟨origin,prev,y,yc,ey⟩ := s.origin out off
  rw [eq,singleton_inj] at ey
  have qc : q ∉ C := ey.symm ▸ yc
  exact ⟨⟨_,q,origin,inF,qc,eq⟩,⟨i,q,out,inF,qc,prev.trans eq⟩⟩

end Supply
#print axioms Supply.stock
#print axioms Supply.prior_label
end EFXNPlusFive.CommonHigh
