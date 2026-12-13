import EFXNPlusFive.CommonInnerPhysical
import EFXNPlusFive.CommonRetained
import EFXNPlusFive.ExteriorUse

/-! Construct the projection input from the actual bare side and its
pre-creation assignment. In particular neither the old exterior
sources nor the new triple's guards are postulated. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A V : I → Finset G} {C D : Finset G}
  {t d u : I} {h z b : G}

noncomputable def outerStock (v : I → G → ℝ) (O : I → Finset G) (t : I) :
    Finset G := by
  classical
  exact (univ.filter (fun i => ¬ Home v O t i)).biUnion O

omit [DecidableEq I] [Fintype G] in
theorem outerStock_exact (i : G) :
    i ∈ outerStock v O t ↔ ∃ j, ¬ Home v O t j ∧ i ∈ O j := by
  classical
  simp [outerStock]

/-- The projection count needs only the old bare labels and the
pre-creation head payment, not the return used in the main [822] cut. -/
structure ProjectionPrior (v : I → G → ℝ) (C D : Finset G) (h : G)
    (O : I → Finset G) (t : I) (V : I → Finset G) : Prop where
  bare : ∀ i, ¬ Home v O t i → ∀ z ∉ C, O i = {z} →
    ∃ j, ¬ Home v O t j ∧ V j = {z}
  cap : ∀ i, ¬ Home v O t i → v i h ≤ value v i (V i)
  paid : ∀ i, ¬ Home v O t i → Heads v i D (value v i (V i))

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem ProjectionPrior.from_prior (pr : Prior v C D h O t V) :
    ProjectionPrior v C D h O t V := ⟨pr.bare,pr.cap,pr.paid⟩

omit [Fintype I] [Fintype G] in
theorem ProjectionPrior.orig {P : Finset I} (old : PaidThree v C P O)
    (hc : h ∈ C) (guard : Early.Guarded v O D) :
    ProjectionPrior v C D h O t O :=
  ⟨fun i io _ _ eq => ⟨i,io,eq⟩,fun i _ => old.paid i h hc,fun i _ => guard i⟩

theorem ExteriorSeed.of_projection_stock {P : Finset I} {rank : I → ℕ}
    (base : Trial v C rank P O) (hc : h ∈ C) (bc : b ∈ C) (zc : z ∉ C)
    (top : ∀ i, v i b ≤ v i h)
    (ds : D ⊆ C) (el : z ∈ outerStock v O t)
    (us : ¬ Home v O t u) (da : ¬ Home v O t d) (du : d ≠ u)
    (pr : ProjectionPrior v C D h O t V)
    (inventory : SideInventory (fun i => ¬ Home v O t i) A
      ((outerStock v O t \ C) ∪ D ∪ {b}))
    (unique : ∀ i j, ¬ Home v O t i → ¬ Home v O t j → ∀ x, x ∈ A i → x ∈ A j → i = j)
    (atD : A u = D) (padded : A d = {z,b})
    (bare : ∀ i, ¬ Home v O t i → i ≠ d → i ≠ u →
      ∃ x, x ∉ insert z C ∧ A i = {x})
    (self : ∀ i, i ≠ d → v i h ≤ value v i (A i) ∧
      v i z ≤ value v i (A i) ∧ Heads v i D (value v i (A i))) :
    ExteriorSeed v O A V t d u C D ((outerStock v O t \ C) ∪ D ∪ {b}) h z b := by
  classical
  have live (x : G) (xc : x ∉ C) (home : x ∈ outerStock v O t) :
      ∃ j, ¬ Home v O t j ∧ O j = {x} := by
    obtain ⟨j,away,mem⟩ := (outerStock_exact x).mp home
    have non : j ∉ P := fun ip => xc ((base.paid.active j ip).2 mem)
    obtain ⟨y,_,eq⟩ := base.paid.bare j non
    have xy : x = y := mem_singleton.mp (eq ▸ mem)
    exact ⟨j,away,xy.symm ▸ eq⟩
  refine ⟨⟨base.nn,da,?_,atD,unique,?_,?_,(fun i x oi xc eq => pr.bare i oi x xc eq),?_,pr.cap,pr.paid,?_,?_,?_,zc,
    live z zc el⟩,us,du,padded,bc,inventory,bare⟩
  · intro i ne
    obtain ⟨cap,zo,hs⟩ := self i ne
    refine ⟨cap,hs,?_⟩
    intro x hx
    rw [padded] at hx ⊢
    have zb : z ≠ b := fun e => zc (e.symm ▸ bc)
    apply Exterior.pair_head v _ _ (card_pair zb) i _ _ hx
    intro y hy
    rcases mem_insert.mp hy with rfl|eq
    · exact zo
    rw [mem_singleton.mp eq]
    exact (top i).trans cap
  · intro j hj sub
    by_cases jd : j = d
    · subst j
      exact (zc (sub (by simp [padded]))).elim
    by_contra ju
    obtain ⟨x,xc,eq⟩ := bare j hj jd ju
    exact xc (mem_insert_of_mem (sub (by simp [eq])))
  · intro j hj notSub
    obtain ⟨x,mem,xc⟩ := not_subset.mp notSub
    have E := (inventory.image x).mpr ⟨j,hj,mem⟩
    have stock : x ∈ outerStock v O t := by
      rcases mem_union.mp E with e|e
      · rcases mem_union.mp e with e|e
        · exact (mem_sdiff.mp e).1
        exact (xc (ds e)).elim
      exact (xc ((mem_singleton.mp e).symm ▸ bc)).elim
    obtain ⟨k,away,eq⟩ := live x xc stock
    exact ⟨k,x,away,mem,xc,eq⟩
  · intro i _
    exact base.paid.paid i h hc
  · intro S ne
    obtain ⟨i,hi,clear⟩ := base.clear S ne
    exact ⟨i,hi,fun j hj ed => clear j hj ed.2.2⟩
  · exact old_no_bare base
  · rw [padded]; simp

#print axioms ExteriorSeed.of_projection_stock
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C D K : Finset G}
  {P : Finset I} {t : I} {a b h : G}

omit [DecidableEq I] in
theorem physical_stocks (paid : PaidThree v C P O)
    (ds : D ⊆ C) (ks : K ⊆ C) (hc : h ∈ C) (ac : a ∈ C) (bc : b ∈ C)
    (dk : Disjoint D K) (hd : h ∉ D) (hk : h ∉ K)
    (aD : a ∉ D) (aK : a ∉ K) (bD : b ∉ D) (bK : b ∉ K)
    (ha : h ≠ a) (hb : h ≠ b) (ab : a ≠ b)
    (full : D.card = 3 → ((D ∪ K) ∪ {h,a,b}) = C) :
    let E := (outerStock v O t \ C) ∪ D ∪ {b}
    let U := (homeStock v O t \ C) ∪ K ∪ {h,a}
    Disjoint E U ∧ (D.card = 3 → E ∪ U = univ) ∧
      (∀ x ∉ C, x ∈ E ∪ U) := by
  classical
  let E := (outerStock v O t \ C) ∪ D ∪ {b}
  let U := (homeStock v O t \ C) ∪ K ∪ {h,a}
  have bare (x : G) (xc : x ∉ C) : x ∈ E ∪ U := by
    obtain ⟨i,ix⟩ := paid.outside x xc
    by_cases home : Home v O t i
    · have sx : x ∈ homeStock v O t := by
        have st : x ∈ (univ.filter (Home v O t)).biUnion O :=
          mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,home⟩,ix⟩
        exact st
      exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨sx,xc⟩)))
    have sx := (outerStock_exact x).mpr ⟨i,home,ix⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨sx,xc⟩)))
  refine ⟨?_,?_,bare⟩
  · apply disjoint_left.mpr
    intro x xe xu
    simp only [mem_union,mem_sdiff,mem_insert,mem_singleton] at xe xu
    rcases xe with (⟨xe,nc⟩|xd)|rfl <;> rcases xu with (⟨xu,nu⟩|xk)|rfl|rfl
    · obtain ⟨i,out,xi⟩ := (outerStock_exact x).mp xe
      change x ∈ (univ.filter (Home v O t)).biUnion O at xu
      obtain ⟨j,jh,xj⟩ := mem_biUnion.mp xu
      exact out ((paid.unique i j x xi xj).symm ▸ (mem_filter.mp jh).2)
    · exact nc (ks xk)
    · exact nc hc
    · exact nc ac
    · exact nu (ds xd)
    · exact disjoint_left.mp dk xd xk
    · exact hd xd
    · exact aD xd
    · exact nu bc
    · exact bK xk
    · exact hb rfl
    · exact ab rfl
  intro d3
  ext x; simp only [mem_univ,iff_true]
  by_cases xc : x ∈ C
  · rw [← full d3] at xc
    simp only [mem_union,mem_insert,mem_singleton] at xc
    rcases xc with (xd|xk)|rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ xd))
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ xk))
    · simp
    · simp
    · simp
  exact bare x xc

#print axioms physical_stocks
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C D K : Finset G}
  {p t m k : I} {h z : G} {rank : I → ℕ}

/-- The arbitrary high pair outside D and h is ruled out from the
actual bare projection. Its potential pad is selected from the true
remaining physical stock, not from the former M receipt. -/
theorem inner_no_high_projected (base : Trial v C rank {p,t,m} O)
    (pout : ¬ Home v O t p) (hm : Home v O t m)
    (eight : C.card = 8) (hc : h ∈ C) (ds : D ⊆ C) (ks : K ⊆ C)
    (sep : Disjoint D K) (hd : h ∉ D) (hk : h ∉ K)
    (sz : D.card = 2 ∨ D.card = 3) (kp : K.card = 2)
    (top : ∀ i x, x ∈ C → v i x ≤ v i h)
    (low : ∀ i, Home v O t i → v i z ≤ v i h ∧ value v i D ≤ v i h)
    (make : ∀ b ∈ C, b ∉ D → ∃ A V d u,
      ExteriorSeed v O A V t d u C D ((outerStock v O t \ C) ∪ D ∪ {b}) h z b)
    (ki : Home v O t k) : value v k K < v k h := by
  classical
  obtain ⟨a,ha,b,hb,ab,left⟩ := inner_residual eight ds ks hc sep hd hk sz kp
  obtain ⟨ac,na⟩ := mem_sdiff.mp ha
  obtain ⟨bc,nb⟩ := mem_sdiff.mp hb
  simp only [mem_insert,mem_union,not_or] at na nb
  have hca : h ≠ a := fun he => na.1 he.symm
  have hcb : h ≠ b := fun he => nb.1 he.symm
  have covers (triple : D.card = 3) : (D ∪ K) ∪ {h,a,b} = C := by
    have empty : (((C \ insert h (D ∪ K)).erase a).erase b) = ∅ := by
      apply card_eq_zero.mp
      simpa [triple] using left
    apply Subset.antisymm
    · exact union_subset (union_subset ds ks) (by simp [insert_subset,hc,ac,bc])
    intro x xc
    by_cases this : x ∈ insert h (D ∪ K)
    · simp only [mem_insert] at this
      rcases this with rfl|mem
      · simp
      exact mem_union_left _ mem
    by_cases xa : x = a
    · simp [xa]
    by_cases xb : x = b
    · simp [xb]
    have mem : x ∈ (((C \ insert h (D ∪ K)).erase a).erase b) :=
      mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,mem_sdiff.mpr ⟨xc,this⟩⟩⟩
    simp [empty] at mem
  have ksH : Disjoint K ({h,a} : Finset G) := by
    refine disjoint_left.mpr ?_
    intro x xK xH
    rcases mem_insert.mp xH with rfl|xe
    · exact hk xK
    exact na.2.2 ((mem_singleton.mp xe) ▸ xK)
  obtain ⟨stockSep,stockCover,outer⟩ := physical_stocks (t:=t) base.paid ds ks hc ac bc
    sep hd hk na.2.1 na.2.2 nb.2.1 nb.2.2 hca hcb ab covers
  obtain ⟨A,V,d,u,s⟩ := make b bc nb.2.1
  exact s.reject_home_pair base hc pout hm ds sz ks (by simp [insert_subset,hc,ac])
    ksH kp (card_pair hca) (by simp) top low stockSep stockCover
    (fun x exc => outer x (fun yes => exc (mem_insert_of_mem yes))) ki

#print axioms inner_no_high_projected
end EFXNPlusFive.CommonTopMenu
