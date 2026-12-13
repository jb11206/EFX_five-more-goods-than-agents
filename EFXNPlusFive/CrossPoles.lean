import EFXNPlusFive.CrossOtherClass
import EFXNPlusFive.CrossMenu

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

local notation "S₀" => outerS v C U X
local notation "T₀" => X.biUnion (headS v C U)
local notation "G₀" => jGraph v C S₀ T₀

/-- Two opposed supports exhaust the two U labels other than the
unique heavy label f α. In particular they determine their classes'
respective cheapest labels. -/
theorem poles (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hi : i ∈ X) (hj : j ∈ X) (sep : ¬Parallel G₀ X i j) :
    ∃ g ∈ U.erase (f α), ∃ u ∈ U.erase (f α), g ≠ u ∧
      Covers v C U i (U.erase g) ∧ Covers v C U j (U.erase u) ∧
      U.erase (f α) = {g,u} ∧ U.erase g = {u,f α} := by
  obtain ⟨g,hg,bill⟩ := a.stage.attain i hi
  obtain ⟨u,hu,other⟩ := a.stage.attain j hj
  have bg := a.stage.charge _ hi _ bill
  have bu := a.stage.charge _ hj _ other
  have gc : g ≠ f α := fun h => a.unsupported bd conf i (h ▸ bg)
  have uc : u ≠ f α := fun h => a.unsupported bd conf j (h ▸ bu)
  have gu : g ≠ u := fun h => sep (conf u hu i hi j hj (h ▸ bg) bu)
  have hc := (a.forced_top bd conf).1
  have gm := mem_erase.mpr ⟨gc,hg⟩
  have um := mem_erase.mpr ⟨uc,hu⟩
  refine ⟨g,gm,u,um,gu,bill,other,?_,?_⟩
  · exact (eq_of_subset_of_card_le (insert_subset gm (singleton_subset_iff.mpr um))
      (by rw [card_pair gu,card_erase_of_mem hc,a.stage.retained.1])).symm
  exact (eq_of_subset_of_card_le (insert_subset (mem_erase.mpr ⟨gu.symm,hu⟩)
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨gc.symm,hc⟩)))
    (by rw [card_pair uc,card_erase_of_mem hg,a.stage.retained.1])).symm

theorem large (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X) (hi : i ∈ X) :
    ∀ u ∈ B s, v i u < v i (f α) := by
  obtain ⟨j,hj,sep⟩ := a.stage.partner hi
  obtain ⟨g,hg,u,hu,_,bill,other,_,eq⟩ := a.poles bd conf hi hj sep
  exact a.stage.external_gain hi hj sep (mem_of_mem_erase hu)
    (a.stage.charge _ hj _ other) (mem_erase.mp hu).1
    (a.stage.charge _ hi _ (show Covers v C U i {u,f α} from eq ▸ bill))

theorem exists_pole (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hg : g ∈ U.erase (f α)) : ∃ i ∈ X, Clears v C S₀ i (U.erase g) := by
  obtain ⟨g₁,_,g₂,_,_,bill,other,eq,_⟩ :=
    a.poles bd conf a.chamber.first a.chamber.hole a.apart
  rw [eq,mem_insert,mem_singleton] at hg
  rcases hg with rfl | rfl
  · exact ⟨p,a.chamber.first,a.stage.charge _ a.chamber.first _ bill⟩
  exact ⟨s,a.chamber.hole,a.stage.charge _ a.chamber.hole _ other⟩

theorem greater_pole (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hg : g ∈ U.erase (f α)) (hi : i ∈ X) :
    ∃ u ∈ U.erase (f α), Away v C U S₀ T₀ X u i ∧ v i g ≤ v i u := by
  obtain ⟨j,hj,sep⟩ := a.stage.partner hi
  obtain ⟨g',hg',u,hu,hne,bill,other,eq,_⟩ := a.poles bd conf hi hj sep
  refine ⟨u,hu,⟨j,hj,sep,a.stage.charge _ hj _ other⟩,?_⟩
  rw [eq,mem_insert,mem_singleton] at hg
  rcases hg with h|h
  · rw [h]; exact (a.stage.best_drop (mem_of_mem_erase hg') (mem_of_mem_erase hu) hne bill).le
  rw [h]

theorem mixed_inside (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hg : g ∈ U.erase (f α)) (hi : i ∈ X) (hy : u ∈ B s) :
    Below v C z i {g,u} := by
  obtain ⟨g',hg',⟨j,hj,sep,pay⟩,le⟩ := a.greater_pole bd conf hg hi
  have ng := disjoint_right.mp a.stage.sepY hy
  have hgu : g ≠ u := fun h => ng (h ▸ mem_of_mem_erase hg)
  have hgu' : g' ≠ u := fun h => ng (h ▸ mem_of_mem_erase hg')
  apply (a.stage.mixed hi hj sep (mem_of_mem_erase hg') pay hy).down
  rw [pair_price _ _ hgu,pair_price _ _ hgu']
  exact add_le_add_left le _

theorem poles_arm (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X) :
    ∃ i, Arm v C U X i {x,y} ∧ ¬ Parallel G₀ X i α ∧
      Clears v C S₀ i {x,f α} ∧ Clears v C S₀ α {b,f α} := by
  obtain ⟨i,arm,sep⟩ := a.reserve_P bd conf
  have hc := (a.forced_top bd conf).1
  refine ⟨i,arm,sep,(a.stage.charge _ arm.place _ arm.charge).up ?_,
    (a.stage.charge _ a.arm _ a.secondArm.charge).up ?_⟩
  · rw [pair_price _ _ a.diff,pair_price _ _ (a.xC hc)]
    exact add_le_add_right (a.large bd conf arm.place _ a.yY).le _
  rw [pair_price _ _ a.bl,pair_price _ _ (a.bC hc)]
  exact add_le_add_right (a.large bd conf a.arm _ a.lY).le _

#print axioms greater_pole
#print axioms mixed_inside
#print axioms poles_arm
end Docket
end EFXNPlusFive.FreeHole
