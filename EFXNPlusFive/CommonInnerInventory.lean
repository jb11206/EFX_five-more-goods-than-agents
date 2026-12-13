import EFXNPlusFive.CommonInnerStitch

/-! Maintain exact label sets when replacing individual slots of a
side. No label may lie in two physical slots, even if it has price
zero or is not used in the price threshold. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O B : I → Finset G}
  {Y : I → Prop} {t r : I} {E T : Finset G}

omit [DecidableEq I] in
theorem SideInventory.off_image (s : SideInventory Y B E) (hr : Y r) (x : G) :
    x ∈ E \ B r ↔ ∃ i, Y i ∧ i ≠ r ∧ x ∈ B i := by
  constructor
  · intro hx
    obtain ⟨i,hi,mem⟩ := (s.image x).mp (mem_sdiff.mp hx).1
    exact ⟨i,hi,fun e => (mem_sdiff.mp hx).2 (e ▸ mem),mem⟩
  rintro ⟨i,hi,ne,hx⟩
  exact mem_sdiff.mpr ⟨(s.image x).mpr ⟨i,hi,hx⟩,fun bad => ne (s.unique i r hi hr x hx bad)⟩

theorem SideInventory.replace (s : SideInventory Y B E) (hr : Y r)
    (fresh : Disjoint T (E \ B r)) :
    SideInventory Y (swapIn B r T) ((E \ B r) ∪ T) := by
  refine ⟨?_,?_⟩
  · intro x
    constructor
    · intro hx
      rcases mem_union.mp hx with off|yes
      · obtain ⟨i,hi,ir,hj⟩ := (s.off_image hr x).mp off
        exact ⟨i,hi,by rwa [swapIn_off _ ir]⟩
      exact ⟨r,hr,by rwa [swapIn_self]⟩
    rintro ⟨i,hi,xm⟩
    by_cases ir : i = r
    · subst i
      rw [swapIn_self] at xm
      exact mem_union_right _ xm
    rw [swapIn_off _ ir] at xm
    exact mem_union_left _ ((s.off_image hr x).mpr ⟨i,hi,ir,xm⟩)
  intro i j hi hj x hx hy
  by_cases ir : i = r <;> by_cases jr : j = r
  · exact ir.trans jr.symm
  · subst i
    rw [swapIn_self] at hx
    rw [swapIn_off _ jr] at hy
    exact (disjoint_left.mp fresh hx ((s.off_image hr x).mpr ⟨j,hj,jr,hy⟩)).elim
  · subst j
    rw [swapIn_off _ ir] at hx
    rw [swapIn_self] at hy
    exact (disjoint_left.mp fresh hy ((s.off_image hr x).mpr ⟨i,hi,ir,hx⟩)).elim
  rw [swapIn_off _ ir] at hx
  rw [swapIn_off _ jr] at hy
  exact s.unique i j hi hj x hx hy

omit [DecidableEq I] [DecidableEq G] in
theorem SideInventory.home_permute (s : SideInventory (Home v O t) B E)
    (τ : Equiv.Perm I) (pin : ∀ i, ¬ Home v O t i → τ i = i) :
    SideInventory (Home v O t) (B ∘ τ) E := by
  apply s.permute τ
  intro i
  constructor
  · intro hi
    by_contra ni
    exact ni (by simpa [pin i ni] using hi)
  intro hi
  by_contra no
  have eq : τ i = i := τ.injective (pin (τ i) no)
  exact no (eq.symm ▸ hi)

omit [DecidableEq I] [DecidableEq G] in
theorem SideInventory.outer_permute (s : SideInventory (fun i => ¬ Home v O t i) B E)
    (τ : Equiv.Perm I) (pin : Fixed v O t τ) :
    SideInventory (fun i => ¬ Home v O t i) (B ∘ τ) E := by
  apply s.permute τ
  intro i
  constructor
  · intro out hi
    rw [pin i hi] at out
    exact out hi
  exact pin.out

#print axioms SideInventory.replace
#print axioms SideInventory.home_permute
#print axioms SideInventory.outer_permute
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O B : I → Finset G}
  {Y : I → Prop} {t r e : I} {E K H : Finset G}

theorem SideInventory.replace_two (s : SideInventory Y B E)
    (hr : Y r) (he : Y e) (ne : r ≠ e)
    (kd : Disjoint K (E \ (B r ∪ B e)))
    (hd : Disjoint H ((E \ (B r ∪ B e)) ∪ K)) :
    SideInventory Y (swapIn (swapIn B r K) e H) ((E \ (B r ∪ B e)) ∪ K ∪ H) := by
  have erase : (E \ B e) \ B r = E \ (B r ∪ B e) := by
    ext x; simp only [mem_sdiff,mem_union]; tauto
  have kFresh : Disjoint K ((E \ B e) \ B r) := by rwa [erase]
  have first : SideInventory Y (swapIn B e ∅) (E \ B e) := by
    simpa using s.replace he (disjoint_empty_left (E \ B e) : Disjoint (∅ : Finset G) (E \ B e))
  have core : SideInventory Y (swapIn (swapIn B e ∅) r K) ((E \ (B r ∪ B e)) ∪ K) := by
    have dis : Disjoint K ((E \ B e) \ swapIn B e ∅ r) := by
      rw [swapIn_off _ ne]
      exact kFresh
    simpa [swapIn_off _ ne,erase] using first.replace hr dis
  have empty : (swapIn (swapIn B e ∅) r K) e = ∅ := by
    rw [swapIn_off _ ne.symm,swapIn_self]
  have last := core.replace (T:=H) he (by simpa [empty] using hd)
  have eq : swapIn (swapIn (swapIn B e ∅) r K) e H = swapIn (swapIn B r K) e H := by
    funext i
    by_cases ie : i = e
    · simp [ie]
    by_cases ir : i = r
    · simp [swapIn,ir,ne]
    simp [swapIn,ie,ir]
  simpa [eq,empty] using last

#print axioms SideInventory.replace_two
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G} {p t m r e : I}

noncomputable def homeStock (v : I → G → ℝ) (O : I → Finset G) (t : I) : Finset G := by
  classical
  exact (univ.filter (Home v O t)).biUnion O

theorem homeStock_exact (paid : PaidThree v C {p,t,m} O) :
    SideInventory (Home v O t) O (homeStock v O t) := by
  refine ⟨?_,fun i j _ _ x => paid.unique i j x⟩
  intro x
  simp [homeStock]

theorem homeStock_after_roots (paid : PaidThree v C {p,t,m} O)
    (pout : ¬ Home v O t p) (hm : Home v O t m) (order : Order t m r e) :
    homeStock v O t \ (O r ∪ O e) = homeStock v O t \ C := by
  have exactStock := homeStock_exact paid
  have hc : O r ∪ O e ⊆ C := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact union_subset (paid.active _ (by simp)).2 (paid.active _ (by simp)).2
  have hr : Home v O t r := by
    rcases order with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .refl
    exact hm
  have he : Home v O t e := by
    rcases order with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hm
    exact .refl
  ext x
  constructor
  · intro hx
    obtain ⟨inHome,out⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨inHome,?_⟩
    intro xc
    obtain ⟨i,hi,xo⟩ := (exactStock.image x).mp inHome
    have ia : i ∈ ({p,t,m} : Finset I) :=
      ((CommonJoint.deck paid).where_active i xo).mp xc
    have rp : i = r ∨ i = e := by
      have nip : i ≠ p := fun eq => pout (eq ▸ hi)
      rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simpa [nip] using ia
      simpa [nip,or_comm] using ia
    apply out
    rcases rp with rfl|rfl
    · exact mem_union_left _ xo
    exact mem_union_right _ xo
  intro hx
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (hc h)⟩

#print axioms homeStock_exact
#print axioms homeStock_after_roots
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I]
variable {v : I → G → ℝ} {O : I → Finset G} {C K H : Finset G} {p t m k : I}

/-- The home side uses its original bare labels and the two designated
pair receipts, and no other old active label survives there. -/
theorem inner_remount_stock (paid : PaidThree v C {p,t,m} O)
    (clr : Clear (Arrow v O)) (pout : ¬ Home v O t p)
    (hm : Home v O t m) (hk : Home v O t k)
    (kc : K ⊆ C) (hc : H ⊆ C) (sep : Disjoint K H) :
    ∃ e R, Home v O t e ∧ k ≠ e ∧
      SideInventory (Home v O t) R ((homeStock v O t \ C) ∪ K ∪ H) ∧
      R k = K ∧ R e = H ∧
      (∀ i, Home v O t i → i ≠ k → i ≠ e →
        ∃ z, z ∉ C ∧ R i = {z} ∧ value v i (O i) ≤ value v i (R i)) := by
  have tm := (distinct paid).2.2
  obtain ⟨r,e,τ,R,ord,rt,pin,eq,rk,re,out,gain⟩ := inner_remount clr tm hm hk K H
  have hR : Home v O t r := by
    rcases ord with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .refl
    exact hm
  have he : Home v O t e := by
    rcases ord with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hm
    exact .refl
  have re' : r ≠ e := by rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> aesop
  have ke : k ≠ e := fun same => re' (rt.endslot.symm.trans (same ▸ pin))
  have stock := homeStock_exact paid
  have trim := homeStock_after_roots paid pout hm ord
  have kd : Disjoint K (homeStock v O t \ (O r ∪ O e)) := by
    rw [trim]
    exact disjoint_left.mpr (fun x h h' => (mem_sdiff.mp h').2 (kc h))
  have hd : Disjoint H ((homeStock v O t \ (O r ∪ O e)) ∪ K) := by
    rw [trim]
    refine disjoint_left.mpr ?_
    intro x h hh
    rcases mem_union.mp hh with hx|hx
    · exact (mem_sdiff.mp hx).2 (hc h)
    exact disjoint_left.mp sep hx h
  have board := stock.replace_two hR he re' kd hd
  have homePin (i : I) (notHome : ¬ Home v O t i) : τ i = i := by
    by_contra moved
    exact notHome (hR.trans (rt.along i moved).1)
  have mounted := board.home_permute τ homePin
  rw [← eq,trim] at mounted
  refine ⟨e,R,he,ke,mounted,rk,re,?_⟩
  intro i hi ik ine
  have nr : τ i ≠ r := fun f => ik (τ.injective (f.trans rt.endslot.symm))
  have ne : τ i ≠ e := fun f => ine (τ.injective (f.trans pin.symm))
  have τhome : Home v O t (τ i) := by
    by_contra out
    have eq' : τ i = i := τ.injective (homePin _ out)
    exact out (eq'.symm ▸ hi)
  have nP : τ i ≠ p := fun e => pout (e ▸ τhome)
  have nonactive : τ i ∉ ({p,t,m} : Finset I) := by
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [nP,nr,ne]
  obtain ⟨z,zc,eqZ⟩ := paid.bare _ nonactive
  refine ⟨z,zc,?_,gain i ik ine⟩
  rw [eq,Function.comp_apply,swapIn_off _ ne,swapIn_off _ nr,eqZ]

#print axioms inner_remount_stock
end EFXNPlusFive.CommonTopMenu
