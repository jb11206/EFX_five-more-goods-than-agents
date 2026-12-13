import EFXNPlusFive.CommonInnerInventory

/-! Finish the two-root projected return from its actual exterior
matching data. The projection contains the two exterior slots and
the original exterior bare labels. The root side is constructed from
the old graph, with its own disjoint physical inventory. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A V : I → Finset G}
  {C D E : Finset G} {t d u : I} {h z b : G}

structure ExteriorSeed (v : I → G → ℝ) (O A V : I → Finset G)
    (t d u : I) (C D E : Finset G) (h z b : G) : Prop
    extends Projection v O A V t d u C D h z where
  uSide : ¬ Home v O t u
  twoSlots : d ≠ u
  padded : A d = {z,b}
  cb : b ∈ C
  inventory : SideInventory (fun i => ¬ Home v O t i) A E
  bare : ∀ i, ¬ Home v O t i → i ≠ d → i ≠ u →
    ∃ x, x ∉ insert z C ∧ A i = {x}

theorem ExteriorSeed.solve (s : ExteriorSeed v O A V t d u C D E h z b) :
    ∃ l j L, ¬ Home v O t l ∧ ¬ Home v O t j ∧ l ≠ j ∧
      SideInventory (fun i => ¬ Home v O t i) L E ∧ L l = D ∧ L j = {z,b} ∧
      (∀ i, ¬ Home v O t i → i ≠ l → i ≠ j →
        ∃ x, x ∉ insert z C ∧ L i = {x}) ∧
      (∀ i, v i h ≤ value v i (L i) ∧ v i z ≤ value v i (L i) ∧
        Heads v i D (value v i (L i))) := by
  obtain ⟨τ,fix,pay⟩ := s.toProjection.fill
  have lSide : ¬ Home v O t (τ.symm u) := by
    intro yes
    exact s.uSide (by simpa using show Home v O t (τ (τ.symm u)) from (fix _ yes).symm ▸ yes)
  have jSide : ¬ Home v O t (τ.symm d) := by
    intro yes
    exact s.region (by simpa using show Home v O t (τ (τ.symm d)) from (fix _ yes).symm ▸ yes)
  refine ⟨τ.symm u,τ.symm d,A ∘ τ,lSide,jSide,
    fun eq => s.twoSlots (τ.symm.injective eq).symm,
    s.inventory.outer_permute τ fix,by simpa using s.right,by simpa using s.padded,?_,?_⟩
  · intro i yi il ij
    apply s.bare (τ i) (fix.out yi)
    · intro eq; exact ij (τ.eq_symm_apply.mpr eq)
    intro eq; exact il (τ.eq_symm_apply.mpr eq)
  intro i
  have atB : b ∈ A d := by rw [s.padded]; simp
  have zb : z ≠ b := fun eq => s.extLabel (eq.symm ▸ s.cb)
  have ez : (A d).erase b = {z} := by
    rw [s.padded]
    ext x
    simp only [mem_erase,mem_insert,mem_singleton]
    constructor
    · rintro ⟨ne,eq|eq⟩
      · exact eq
      exact (ne eq).elim
    rintro rfl
    exact ⟨zb,Or.inl rfl⟩
  obtain ⟨hi,dh,heads⟩ := pay i
  refine ⟨hi,?_,dh⟩
  simpa only [ez,value,sum_singleton,Function.comp_apply] using heads b atB

#print axioms ExteriorSeed.solve
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A V : I → Finset G}
  {C D E K H : Finset G} {p t d u m k : I} {h z b : G} {rank : I → ℕ}

/-- A proposed high home-side pair, disjoint from the retained
exterior projection and the second root's pair, yields an actual
complete map or an actual paid four-pair entry. The two sides exhaust
their specified labels, and each literal head is accounted for. -/
theorem ExteriorSeed.reject_home_pair (s : ExteriorSeed v O A V t d u C D E h z b)
    (base : Trial v C rank {p,t,m} O) (hc : h ∈ C)
    (pout : ¬ Home v O t p) (hm : Home v O t m)
    (ds : D ⊆ C) (size : D.card = 2 ∨ D.card = 3)
    (ks : K ⊆ C) (hs : H ⊆ C) (kh : Disjoint K H)
    (kc : K.card = 2) (twoH : H.card = 2) (inH : h ∈ H)
    (top : ∀ i x, x ∈ C → v i x ≤ v i h)
    (low : ∀ i, Home v O t i → v i z ≤ v i h ∧ value v i D ≤ v i h)
    (stockSep : Disjoint E ((homeStock v O t \ C) ∪ K ∪ H))
    (cover : D.card = 3 → E ∪ ((homeStock v O t \ C) ∪ K ∪ H) = univ)
    (outerCover : ∀ x, x ∉ insert z C → x ∈ E ∪ ((homeStock v O t \ C) ∪ K ∪ H))
    (hk : Home v O t k) :
    value v k K < v k h := by
  apply lt_of_not_ge
  intro high
  obtain ⟨e,R,he,ke,rInv,rk,re,rbare⟩ := inner_remount_stock
    base.paid base.clear pout hm hk ks hs kh
  obtain ⟨l,j,L,lo,jo,lj,lInv,left,slot,lbare,lpay⟩ := s.solve
  have lk : l ≠ k := fun eq => lo (eq.symm ▸ hk)
  have le : l ≠ e := fun eq => lo (eq.symm ▸ he)
  have jk : j ≠ k := fun eq => jo (eq.symm ▸ hk)
  have je : j ≠ e := fun eq => jo (eq.symm ▸ he)
  let B := splice v O L R t
  have atD : splice v O L R t l = D := (splice_outer lo).trans left
  have atZ : splice v O L R t j = {z,b} := (splice_outer jo).trans slot
  have atK : splice v O L R t k = K := (splice_home hk).trans rk
  have atH : splice v O L R t e = H := (splice_home he).trans re
  let P : Finset I := {l,j,k,e}
  have bare : ∀ i ∉ P, ∃ x, x ∉ insert z C ∧ B i = {x} := by
    intro i no
    have il : i ≠ l := fun eq => no (by simp [P,eq])
    have ij : i ≠ j := fun eq => no (by simp [P,eq])
    have ik : i ≠ k := fun eq => no (by simp [P,eq])
    have ie : i ≠ e := fun eq => no (by simp [P,eq])
    by_cases home : Home v O t i
    · obtain ⟨x,xc,bundle,_⟩ := rbare i home ik ie
      have neZ : x ≠ z := by
        intro eq
        have leftZ : z ∈ E := by
          apply (lInv.image z).mpr
          exact ⟨j,jo,by simp [slot]⟩
        have rightZ := (rInv.image z).mpr ⟨i,home,by simp [bundle,eq]⟩
        exact disjoint_left.mp stockSep leftZ rightZ
      exact ⟨x,by simp [neZ,xc],(splice_home home).trans bundle⟩
    obtain ⟨x,out,eq⟩ := lbare i home il ij
    exact ⟨x,out,(splice_outer home).trans eq⟩
  have prices : ∀ i, v i h ≤ value v i (B i) ∧ v i z ≤ value v i (B i) ∧
      Heads v i D (value v i (B i)) := by
    intro i
    by_cases home : Home v O t i
    · show v i h ≤ value v i (splice v O L R t i) ∧
        v i z ≤ value v i (splice v O L R t i) ∧
        Heads v i D (value v i (splice v O L R t i))
      rw [splice_home home]
      have floor : v i h ≤ value v i (R i) := by
        by_cases ik : i = k
        · subst i
          rwa [rk]
        by_cases ie : i = e
        · subst i
          rw [re]
          exact atom_le base.nn _ inH
        exact (base.paid.paid i h hc).trans (rbare i home ik ie).choose_spec.2.2
      obtain ⟨bl,dl⟩ := low i home
      exact ⟨floor,bl.trans floor,heads_of_ge base.nn (dl.trans floor)⟩
    show v i h ≤ value v i (splice v O L R t i) ∧
      v i z ≤ value v i (splice v O L R t i) ∧
      Heads v i D (value v i (splice v O L R t i))
    rw [splice_outer home]
    exact lpay i
  have zb : z ≠ b := fun eq => s.extLabel (eq.symm ▸ s.cb)
  have zsize : ({z,b} : Finset G).card = 2 := card_pair zb
  have subZ : ({z,b} : Finset G) ⊆ insert z C := by
    intro x hx
    rcases mem_insert.mp hx with rfl|xe
    · exact mem_insert_self _ _
    exact mem_insert_of_mem ((mem_singleton.mp xe).symm ▸ s.cb)
  rcases size with d2|d3
  · apply base.no4
    refine ⟨insert z C,P,B,?_⟩
    apply splice_paid lInv rInv stockSep outerCover P ?_ ?_ bare top
      (fun i => ⟨(prices i).1,(prices i).2.1⟩)
    · simp [P,lj,lk,le,jk,je,ke,card_insert_of_notMem]
    intro i ip
    simp only [P,mem_insert,mem_singleton] at ip
    rcases ip with rfl|rfl|rfl|rfl
    · exact ⟨by rwa [atD],by rw [atD]; exact ds.trans (subset_insert _ _)⟩
    · exact ⟨by rwa [atZ],by rw [atZ]; exact subZ⟩
    · exact ⟨by rwa [atK],by rw [atK]; exact ks.trans (subset_insert _ _)⟩
    exact ⟨by rwa [atH],by rw [atH]; exact hs.trans (subset_insert _ _)⟩
  apply base.no
  apply splice_lit lInv rInv stockSep (cover d3) ?_ ?_ base.nn top prices
  · intro i
    by_cases ip : i ∈ P
    · simp only [P,mem_insert,mem_singleton] at ip
      rcases ip with rfl|rfl|rfl|rfl
      · exact Or.inr atD
      · exact Or.inl (atZ ▸ zsize.le)
      · exact Or.inl (atK ▸ kc.le)
      exact Or.inl (atH ▸ twoH.le)
    obtain ⟨x,_,bX⟩ := bare i ip
    exact Or.inl (by change (B i).card ≤ 2; simp [bX])
  intro i i2
  by_cases ip : i ∈ P
  · simp only [P,mem_insert,mem_singleton] at ip
    rcases ip with rfl|rfl|rfl|rfl
    · have dEq : D.card = 2 := by rwa [atD] at i2
      omega
    · exact by rw [atZ]; exact subZ
    · exact by rw [atK]; exact ks.trans (subset_insert _ _)
    exact by rw [atH]; exact hs.trans (subset_insert _ _)
  obtain ⟨x,_,eq⟩ := bare i ip
  change (B i).card = 2 at i2
  simp [eq] at i2

#print axioms ExteriorSeed.reject_home_pair
end EFXNPlusFive.CommonTopMenu
