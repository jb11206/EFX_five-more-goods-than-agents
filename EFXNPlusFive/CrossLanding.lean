import EFXNPlusFive.CrossPoles
import EFXNPlusFive.CrossCorner

/-! The set of residual goods for an actual pair of simultaneous
reservations. Each exterior trial pays every old head. -/
namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

section Outside

variable {I G : Type*} {v : I → G → ℝ} {C D J K Q S T U V Y : Finset G}
    {X : Finset I} {i j t : I} {R : I → Finset G} {k z : G}
    [DecidableEq G] [DecidableEq I] [Fintype G]

structure Landing (v : I → G → ℝ) (C : Finset G) (X : Finset I)
    (z k : G) (V : Finset G) : Prop where
  pair : ∀ t ∉ X, ∀ J ⊆ V, J.card = 2 → Below v C k t J
  triple : ∀ t ∉ X, ∀ J ⊆ V, J.card = 3 →
    (∀ i ∈ X, ∀ u ∈ J, Below v C z i (J.erase u)) → Below v C k t J

theorem Court.landing (a : Court v C U S T X D Y R z k)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hK : K.card = 2 ∧ K ⊆ C) (hV : V ⊆ C)
    (hQV : Disjoint Q V) (hKV : Disjoint K V) (hKQ : Disjoint K Q)
    (hi : i ∈ X) (hj : j ∈ X) (different : ¬ Parallel (jGraph v C S T) X i j)
    (hk : Clears v C S i K) (hq : Clears v C S j Q) : Landing v C X z k V := by
  have pair (t : I) (ht : t ∉ X) (J : Finset G) (hJ : J ⊆ V) (hc : J.card = 2) :
      Below v C k t J :=
    a.pair_L hQ hK ⟨hc,hJ.trans hV⟩ (hQV.mono_right hJ) (hKV.mono_right hJ) hKQ
      hi hj different (hk.at a.reserve) (hq.at a.reserve) ht
  refine ⟨pair,?_⟩
  intro t ht J hJ hc inner
  apply a.triple_L hQ hK ⟨by rw [hc]; decide,hJ.trans hV⟩ (hQV.mono_right hJ)
    (hKV.mono_right hJ) hKQ hi hj different hk hq inner _ ht
  exact fun s hs u hu => pair s hs _ ((erase_subset _ _).trans hJ)
    (by rw [card_erase_of_mem hu,hc])

end Outside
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

theorem ordinary_landing (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hg : g ∈ U.erase (f α)) (hu : u ∈ B s) (ne : u ≠ m) :
    Landing v C X z k (insert g ((B s).erase u)) := by
  obtain ⟨i,arm,sep,xc,bc⟩ := a.poles_arm bd conf
  have hgc := (mem_erase.mp hg).1
  have hgU := mem_of_mem_erase hg
  have hc := (a.forced_top bd conf).1
  have hV := (a.stage.replacement hgU hu).2
  have safe (v' : G) (hv' : v' ∈ B e) :
      Disjoint ({v',f α} : Finset G) (insert g ((B s).erase u)) := by
    have gv : g ≠ v' := fun h => disjoint_right.mp a.stage.sep hv' (h ▸ hgU)
    have vy : v' ∉ (B s).erase u := fun h => disjoint_left.mp a.stage.arms hv' (mem_of_mem_erase h)
    have cy : f α ∉ (B s).erase u := fun h => disjoint_left.mp a.stage.sepY hc (mem_of_mem_erase h)
    exact disjoint_insert_right.mpr ⟨by simp [hgc,gv],
      disjoint_insert_left.mpr ⟨vy,disjoint_singleton_left.mpr cy⟩⟩
  rcases a.fork.avoid hu ne with avoid|avoid
  · have hQ : ({b,f α} : Finset G).card = 2 ∧ ({b,f α} : Finset G) ⊆ C :=
      ⟨card_pair (a.bC hc),insert_subset (a.stage.packet.2 a.bD) (singleton_subset_iff.mpr (a.mark _))⟩
    have hKQ : Disjoint ({x,y} : Finset G) {b,f α} :=
      disjoint_insert_right.mpr ⟨disjoint_right.mp a.fork.separate (mem_insert_self _ _),
        disjoint_singleton_right.mpr (disjoint_right.mp arm.apart hc)⟩
    exact a.stage.landing hQ arm.pair hV (safe _ a.bD)
      (disjoint_insert_right.mpr ⟨disjoint_right.mp arm.apart hgU,avoid⟩) hKQ
      arm.place a.arm sep (a.stage.charge _ arm.place _ arm.charge) bc
  have hK : ({x,f α} : Finset G).card = 2 ∧ ({x,f α} : Finset G) ⊆ C :=
    ⟨card_pair (a.xC hc),insert_subset (a.stage.packet.2 a.xD) (singleton_subset_iff.mpr (a.mark _))⟩
  have hKQ : Disjoint ({x,f α} : Finset G) {b,l} :=
    disjoint_insert_left.mpr ⟨disjoint_left.mp a.fork.separate (mem_insert_self _ _),
      disjoint_singleton_left.mpr (disjoint_right.mp a.secondArm.apart hc)⟩
  exact a.stage.landing a.secondArm.pair hK hV
    (disjoint_insert_right.mpr ⟨disjoint_right.mp a.secondArm.apart hgU,avoid⟩)
    (safe _ a.xD) hKQ arm.place a.arm sep xc
    (a.stage.charge _ a.arm _ a.secondArm.charge)

theorem mixed_outside (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hg : g ∈ U.erase (f α)) (hu : u ∈ B s) (hi : i ∉ X) : Below v C k i {g,u} := by
  have ng := disjoint_right.mp a.stage.sepY hu
  have hgu : g ≠ u := fun h => ng (h ▸ mem_of_mem_erase hg)
  by_cases h : u = y
  · apply (a.ordinary_landing bd conf hg a.lY a.distinctLabels).pair i hi _ _ (card_pair hgu)
    exact insert_subset_insert _ (singleton_subset_iff.mpr (mem_erase.mpr ⟨h ▸ a.yLne,hu⟩))
  apply (a.ordinary_landing bd conf hg a.yY a.yMne).pair i hi _ _ (card_pair hgu)
  exact insert_subset_insert _ (singleton_subset_iff.mpr (mem_erase.mpr ⟨h,hu⟩))

theorem ordinary_head (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hg : g ∈ U.erase (f α)) (hu : u ∈ B s) (ne : u ≠ m) (hi : i ∉ X) :
    Below v C k i (insert g ((B s).erase u)) :=
  (a.ordinary_landing bd conf hg hu ne).triple i hi _ Subset.rfl
    (a.stage.replacement (mem_of_mem_erase hg) hu).1
    (fun _ hj => a.stage.change_inside (mem_of_mem_erase hg) hu
      (fun _ h' _ h => a.mixed_inside bd conf hg h' h) hj)

theorem replace_paid (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hg : g ∈ U.erase (f α)) (hu : u ∈ B s) (hi : i ∉ X) :
    Covers v C (insert g ((B s).erase u)) i (R i) := by
  have h := a.guarded i hi
  refine ⟨h.1,?_⟩
  apply insert_heads (test := fun D => value v i D ≤ value v i (R i))
    (fun h => disjoint_left.mp a.stage.sepY (mem_of_mem_erase hg) (mem_of_mem_erase h))
    (by rw [card_erase_of_mem hu,a.stage.pool.1]) (h.2 _ hu)
  exact fun _ h' => ((a.mixed_outside bd conf hg (mem_of_mem_erase h') hi).lt (a.stage.cheap _ hi)).le

theorem replace_inside (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hg : g ∈ U.erase (f α)) (hu : u ∈ B s) (hi : i ∈ X) :
    Below v C z i (insert g ((B s).erase u)) := by
  obtain ⟨g',hg',⟨j,hj,sep,pay⟩,le⟩ := a.greater_pole bd conf hg hi
  have g'U := mem_of_mem_erase hg'
  have gy (a' : G) (ha' : a' ∈ U) : a' ∉ (B s).erase u :=
    fun h => disjoint_left.mp a.stage.sepY ha' (mem_of_mem_erase h)
  have hle : value v i (insert g ((B s).erase u)) ≤ value v i (insert g' ((B s).erase u)) := by
    rw [value, value, sum_insert (gy _ (mem_of_mem_erase hg)),sum_insert (gy _ g'U)]
    exact add_le_add_left le _
  apply Below.down _ hle
  have h := a.stage.replacement g'U hu
  have se := a.stage.inlay g'U
  have sub := insert_subset_insert g' (erase_subset u (B s))
  exact a.stage.triple_X (a.stage.rest_shape g'U) ⟨by rw [h.1];decide,h.2⟩
    (a.stage.sep.mono_left (erase_subset _ _)) (se.2.1.symm.mono_left sub)
    (se.2.2.symm.mono_left sub) hi hj sep (pay.at a.label)
    (fun _ ht => a.stage.change_inside g'U hu (fun _ h₁ _ h₂ => a.mixed_inside bd conf hg' h₁ h₂) ht)
    (fun _ ht => (a.replace_paid bd conf hg' hu ht).2)

theorem quart_heads (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hg : g ∈ U.erase (f α)) (i : I) (hi : i ∈ X) (u : G) (hu : u ∈ insert g (B s)) :
    Below v C z i ((insert g (B s)).erase u) := by
  by_cases h : u = g
  · subst u
    rw [erase_insert (disjoint_left.mp a.stage.sepY (mem_of_mem_erase hg))]
    exact a.stage.pool_whole hi
  rw [erase_insert_of_ne (Ne.symm h)]
  exact a.replace_inside bd conf hg ((mem_insert.mp hu).resolve_left h) hi

#print axioms ordinary_landing
#print axioms quart_heads
end Docket
end EFXNPlusFive.FreeHole
