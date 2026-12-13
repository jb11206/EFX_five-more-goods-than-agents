import EFXNPlusFive.FreeDocket
import EFXNPlusFive.CrossSupport

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu
open EFXNPlusFive.Quartet (Walk Clear source_path no_loop)

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C U : Finset G} {f : I → G} {W N B R : I → Finset G}
    {s r e p q t α w : I} {P E Z X : Finset I} {d x y b l m z k : G}

namespace Docket
variable (a : Docket v C f W s P N U r E B Z e p q t d x y b l m α X w R z k)
    {i j : I} {c u g : G} {J K D : Finset G}
include a

theorem stage : Court v C U (outerS v C U X) (X.biUnion (headS v C U)) X
    (B e) (B s) R z k :=
  a.court a.choice.toInventory a.generic a.clear a.hv a.floor a.mark a.top a.h8 a.no a.no4

theorem firstArm : Arm v C U X p {x,y} := a.left_arm a.choice.toInventory a.floor
theorem secondArm : Arm v C U X α {b,l} := a.other_arm a.choice.toInventory a.floor a.hu

theorem xD : x ∈ B e := by rw [a.new_pair]; simp
theorem bD : b ∈ B e := by rw [a.new_pair]; simp
theorem yY : y ∈ B s := by rw [a.new_pool]; simp
theorem lY : l ∈ B s := by rw [a.new_pool]; simp
theorem mY : m ∈ B s := by rw [a.new_pool]; simp

theorem yLne : y ≠ l := fun h => a.yL (by rw [h]; simp)
theorem yMne : y ≠ m := fun h => a.yL (by rw [h]; simp)

theorem xC (hc : c ∈ U) : x ≠ c :=
  fun h => disjoint_left.mp a.stage.sep hc (h ▸ a.xD)
theorem bC (hc : c ∈ U) : b ≠ c :=
  fun h => disjoint_left.mp a.stage.sep hc (h ▸ a.bD)

theorem pd : d ∈ N s := by rw [a.original]; simp
theorem nd : d ∉ N q := fun h => a.qs a.choice.toInventory (a.choice.unique _ _ _ h a.pd)

theorem xcRise (hc : c ∈ U) (high : v p y < v p c) :
    value v p (N p) < value v p {x,c} := by
  rw [a.left_pair, pair_price _ _ a.diff, pair_price _ _ (a.xC hc)]
  exact add_lt_add_right high _

/-- The direct swap on the original labels changes only p. The
physical residual is qualified whenever it buys a largest core
atom even at a single row, including the vacancy. -/
theorem first_cut (hc : c ∈ U) (high : v p y < v p c) (i : I) :
    value v i (insert y (insert d (U.erase c))) < v i (f i) := by
  let D := insert y (insert d (U.erase c))
  let M : I → Finset G := Function.update N p {x,c}
  have dp : D ⊆ C := insert_subset (a.stage.pool.2 a.yY)
    (insert_subset (a.choice.quartet.2 a.pd) ((erase_subset _ _).trans a.stage.retained.2))
  have xc : ({x,c} : Finset G) ⊆ C := insert_subset (a.stage.packet.2 a.xD)
    (singleton_subset_iff.mpr (a.stage.retained.2 hc))
  have uq : ∀ g ∈ N q, g ≠ y ∧ g ≠ d ∧ g ∉ U := by
    intro g hg
    exact ⟨fun h => a.different (a.choice.unique _ _ _ a.yin (h ▸ hg)),
      fun h => a.nd (h ▸ hg),
      fun h => a.qs a.choice.toInventory (a.choice.unique _ _ _ hg (a.sub h))⟩
  have dq : Disjoint (N q) D := by
    refine disjoint_left.mpr ?_
    intro g hg
    obtain ⟨hy,hd,hu⟩ := uq _ hg
    simp [D, hy, hd, hu]
  have hp := a.ps a.choice.toInventory
  have xy := a.diff
  have xd : x ≠ d := fun h => hp (a.choice.unique _ _ _ a.xin (h.symm ▸ a.pd))
  have xu : x ∉ U := fun h => hp (a.choice.unique _ _ _ a.xin (a.sub h))
  have cy : c ≠ y := fun h => disjoint_left.mp a.stage.sepY hc (h.symm ▸ a.yY)
  have cd : c ≠ d := fun h => a.fresh (h ▸ hc)
  have xd' : Disjoint ({x,c} : Finset G) D := by simp [D,xy.symm,xd.symm,xu,cy.symm,cd.symm]
  have xq : Disjoint ({x,c} : Finset G) (N q) := by
    simp [show x ∉ N q from fun h => a.different (a.choice.unique _ _ _ a.xin h),
      show c ∉ N q from fun h => (uq _ h).2.2 hc]
  have mp : M p = {x,c} := Function.update_self _ _ _
  have mq : M q = N q := Function.update_of_ne a.different.symm _ _
  have gain : Improves v s N M := by
    have h := a.xcRise hc high
    refine ⟨?_,p,hp,mp.symm ▸ h⟩
    intro j _
    by_cases hj : j = p
    · subst j; rw [mp]; exact h.le
    rw [show M j = N j from Function.update_of_ne hj _ _]
  apply lt_of_not_ge
  intro h
  apply a.choice.return_pairs (X := M) a.h8 a.hv dp
    ⟨i,fun g hg => (a.top _ g hg).trans h⟩ _ _ _ (Equiv.refl I) rfl gain
  · intro j hj
    rw [a.roots, mem_insert, mem_singleton] at hj
    rcases hj with rfl|rfl
    · rw [mp]; exact ⟨card_pair (a.xC hc),fun _ hg => mem_sdiff.mpr
        ⟨xc hg,disjoint_left.mp xd' hg⟩⟩
    rw [mq]; exact ⟨(a.choice.pair _ a.other).1,fun _ hg => mem_sdiff.mpr
      ⟨(a.choice.pair _ a.other).2 hg,disjoint_left.mp dq hg⟩⟩
  · intro j hj i hi hne
    change j ∈ P at hj
    change i ∈ P at hi
    rw [a.roots, mem_insert, mem_singleton] at hj hi
    change Disjoint (M j) (M i)
    rcases hj with rfl|rfl <;> rcases hi with rfl|rfl
    · exact (hne rfl).elim
    · rw [mp,mq]; exact xq
    · rw [mq,mp]; exact xq.symm
    exact (hne rfl).elim
  exact fun j hj => Function.update_of_ne (show j ≠ p from fun h => hj (h.symm ▸ a.initial)) _ _

theorem dY (bd : b ≠ d) : d ∈ ({l,m} : Finset G) := by
  have h : d ∈ insert b ({l,m} : Finset G) := by rw [← a.right_pool]; simp
  exact (mem_insert.mp h).resolve_left bd.symm

/-- The release is carried along a real right path. The initial
buyer is not assumed to be the original holder q. -/
theorem release_path (bd : b ≠ d) (hc : c ∈ U) (high : v p y < v p c) :
    ∃ g ∈ ({l,m} : Finset G), g ≠ d ∧ ∃ i, Walk (edge v s N) q i ∧
      value v i (N i) < value v i {y,g} := by
  obtain ⟨J,hJ,h2,⟨i,his,buy⟩,_⟩ := a.release
  have hi := a.release_out a.hv a.floor his hJ buy
  have path := a.dominates a.choice.toInventory a.generic hi
  have hne : N i ≠ J := fun he => bd (a.equality a.choice.toInventory hi hJ h2 he).2.2.2
  have hgt := lt_of_le_of_ne buy ((a.generic i).ne hne)
  rw [a.new_pool] at hJ
  have hy : y ∈ J := by
    by_contra hn
    apply hgt.not_ge
    apply a.right_floor i path J _ h2
    exact fun _ h => mem_insert_of_mem ((mem_insert.mp (hJ h)).resolve_left (fun e => hn (e ▸ h)))
  obtain ⟨g,hg⟩ := card_eq_one.mp (show (J.erase y).card = 1 by rw [card_erase_of_mem hy,h2])
  have hgm := mem_erase.mp (show g ∈ J.erase y by rw [hg]; simp)
  have hgL := (mem_insert.mp (hJ hgm.2)).resolve_left hgm.1
  rw [show J = {y,g} by rw [← hg,insert_erase hy]] at hgt
  refine ⟨g,hgL,?_,i,path,hgt⟩
  intro he
  subst g
  have sub : ({y,d} : Finset G) ⊆ insert y (insert d (U.erase c)) := by simp
  exact (a.first_cut hc high i).not_ge
    ((a.floor i his (f i) (a.mark i)).trans
      (hgt.le.trans (value_mono_of_nonnegative v a.hv i sub)))

/-- The two paths are separated by exclusion of the first buyer
from the whole right cone. Either arm of the new pair may be used.
The implementation keeps every old price (at least) and demands
a literal largest-atom witness for the actual leftover stock. -/
theorem double_cut {u' : G} (bd : b ≠ d) (hc : c ∈ U)
    (hu : u ∈ B e) (hu' : u' ∈ B e) (une : u ≠ u')
    (hg : g ∈ B s) (gd : g ≠ d) (gy : g ≠ y)
    (left : Walk (edge v s N) p i) (sep : ¬ Walk (edge v s N) q i)
    (gain : value v i (N i) < value v i {u,c})
    (right : Walk (edge v s N) q j) (rise : value v j (N j) < value v j {y,g})
    (t' : I) :
    value v t' (insert u' (insert d (U.erase c))) < v t' (f t') := by
  let D := insert u' (insert d (U.erase c))
  have hd : d ∈ B s := by rw [a.new_pool]; exact mem_insert_of_mem (a.dY bd)
  have dp : D ⊆ C := insert_subset (a.stage.packet.2 hu')
    (insert_subset (a.stage.pool.2 hd) ((erase_subset _ _).trans a.stage.retained.2))
  have away (v' : G) (hv' : v' ∈ B s) (hne : v' ≠ d) : v' ∉ D := by
    have hvu : v' ≠ u' := fun h => disjoint_left.mp a.stage.arms hu' (h ▸ hv')
    have hu'' := disjoint_right.mp a.stage.sepY hv'
    simp [D,hvu,hne,hu'']
  have yd : y ≠ d := fun h => a.yL (h.symm ▸ a.dY bd)
  have bye := away y a.yY yd
  have byG := away g hg gd
  have ou : u ∉ U := disjoint_right.mp a.stage.sep hu
  have uc : u ≠ c := fun h => ou (h.symm ▸ hc)
  have ud : u ≠ d := fun h => disjoint_left.mp a.stage.arms hu (h.symm ▸ hd)
  have cu : c ≠ u' := fun h => disjoint_right.mp a.stage.sep hu' (h ▸ hc)
  have cd : c ≠ d := fun h => a.fresh (h ▸ hc)
  have cD : c ∉ D := by simp [D,cu,cd]
  have uD : u ∉ D := by simp [D,une,ud,ou]
  have J : ({u,c} : Finset G) ⊆ C \ D := insert_subset
    (mem_sdiff.mpr ⟨a.stage.packet.2 hu,uD⟩)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨a.stage.retained.2 hc,cD⟩))
  have K : ({y,g} : Finset G) ⊆ C \ D := insert_subset
    (mem_sdiff.mpr ⟨a.stage.pool.2 a.yY,bye⟩)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨a.stage.pool.2 hg,byG⟩))
  have apart : Disjoint ({u,c} : Finset G) {y,g} := by
    have hy : ({y,g} : Finset G) ⊆ B s := insert_subset a.yY (singleton_subset_iff.mpr hg)
    exact (disjoint_insert_left.mpr ⟨disjoint_left.mp a.stage.arms hu,
      disjoint_singleton_left.mpr (disjoint_left.mp a.stage.sepY hc)⟩).mono_right hy
  apply lt_of_not_ge
  intro h
  exact a.choice.both a.h8 a.hv dp ⟨t',fun g hg => (a.top _ g hg).trans h⟩
    a.roots a.different left right sep J (card_pair uc) K (card_pair gy.symm) apart gain rise

#print axioms first_cut
#print axioms release_path
#print axioms double_cut
end Docket
end EFXNPlusFive.FreeHole
