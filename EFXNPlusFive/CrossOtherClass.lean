import EFXNPlusFive.CrossOriginalArms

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

/-- A singleton at a real N-source must cost more at the vacancy
than U itself. Otherwise pad it with the actual free good d. -/
theorem bare_expensive (his : i ≠ s) (src : ∀ j, ¬edge v s N j i)
    (eq : N i = {g}) : value v s U < value v s (N i) := by
  apply lt_of_not_ge
  intro h
  obtain ⟨X,free,cover⟩ := a.placement a.hv a.floor a.choice.toInventory a.hu a.original a.fresh
  apply a.no
  apply append_free (q := i) a.hv X.unique free cover X.efx
  rw [offer_off _ his]
  intro j z' hz'
  rcases mem_insert.mp hz' with he|he
  · subst z'
    have hdn : d ∉ N i := fun hd => his (a.choice.unique _ _ _ hd a.pd)
    rw [erase_insert hdn]
    by_cases hjs : j = s
    · subst j; rwa [offer_here]
    rw [offer_off _ hjs]; exact old_price src his j hjs
  rw [eq,mem_singleton] at he
  subst z'
  have hgd : d ≠ g := fun h => his (a.choice.unique _ _ _ (by rw [eq,h];simp) a.pd)
  rw [eq,erase_insert_of_ne hgd,erase_singleton,insert_empty_eq]
  have cost := (a.cost a.floor a.hu j).1 d (a.choice.quartet.2 a.pd)
  simpa [value] using cost

theorem outside_X (off : ¬ Walk (edge v s N) q i) : i ∈ X :=
  by_contra fun h => off (a.follow i h)

theorem far_bare (hi : i ≠ s) (pout : ¬ Walk (edge v s N) p i)
    (qout : ¬ Walk (edge v s N) q i) :
    ∃ g, N i = {g} ∧ g ∈ G₀ i := by
  have hip : i ∉ P := by
    rw [a.roots, mem_insert,mem_singleton]
    rintro (he|he)
    · exact pout (he ▸ .refl)
    exact qout (he ▸ .refl)
  obtain ⟨g,hg,eq⟩ := a.choice.bare _ hi hip
  exact ⟨g,eq,a.stage.enlarge _ (a.outside_X qout)
    (mem_headS.mpr ⟨hg,eq ▸ a.before a.floor i hi⟩)⟩

/-- Trace predecessors at the original strict N prices. Acyclicity
in the induced forbidden set gives a genuine bare source. Its singleton
is eligible at both the vacancy and the source, contradicting the
absence of cross-class labels. No assumption of unchanged B seats is needed. -/
theorem far_class (duet : Duet G₀ X p s) (hi : i ≠ s)
    (pout : ¬ Walk (edge v s N) p i) (qout : ¬ Walk (edge v s N) q i) :
    Parallel G₀ X s i := by
  classical
  by_contra sep
  let V := X.filter fun j => j ≠ s ∧ ¬ Walk (edge v s N) p j ∧
    ¬ Walk (edge v s N) q j ∧ ¬ Parallel G₀ X s j
  have hV : i ∈ V := mem_filter.mpr ⟨a.outside_X qout,hi,pout,qout,sep⟩
  obtain ⟨j,hj,src⟩ := a.clear V ⟨i,hV⟩
  obtain ⟨jx,js,jp,jq,jout⟩ := mem_filter.mp hj
  obtain ⟨g,eq,hg⟩ := a.far_bare js jp jq
  have hgT := (mem_jGraph.mp hg).1
  have real : ∀ l, ¬edge v s N l j := by
    intro u hu
    have up : ¬ Walk (edge v s N) p u := fun h => jp (h.tail hu)
    have uq : ¬ Walk (edge v s N) q u := fun h => jq (h.tail hu)
    have ux := a.outside_X uq
    have bill := a.stage.charge u ux _ (a.before a.floor u hu.1)
    have gu : g ∈ G₀ u := mem_jGraph.mpr ⟨hgT,bill.up (eq ▸ hu.2.2.le)⟩
    have parallel := duet.no_cross a.stage.low ux jx gu hg
    exact src u (mem_filter.mpr ⟨ux,hu.1,up,uq,fun h => jout
      (a.stage.low.trans ux h parallel)⟩) hu
  have cost := a.bare_expensive js real eq
  have bill := a.stage.charge _ a.chamber.hole _ a.hu
  have gs : g ∈ G₀ s := mem_jGraph.mpr ⟨hgT,bill.up (eq ▸ cost.le)⟩
  exact jout (duet.no_cross a.stage.low a.chamber.hole jx gs hg)

theorem reaches (duet : Duet G₀ X p s) (hi : i ∈ X)
    (cls : Parallel G₀ X p i) (qout : ¬Walk (edge v s N) q i) :
    Walk (edge v s N) p i := by
  have his : i ≠ s := fun h => duet.apart (h ▸ cls)
  by_contra pout
  exact (duet.right a.stage.low hi).mp (a.far_class duet his pout qout) cls

theorem surge (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X) :
    value v α (offer s N U α) < value v α {b,f α} := by
  have hc := (a.forced_top bd conf).1
  have hle := a.top α l (a.stage.pool.2 a.lY)
  refine a.dear.trans_le ?_
  rw [pair_price _ _ a.bl,pair_price _ _ (a.bC hc)]
  exact add_le_add_right hle _

theorem third_cut (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (cls : Parallel G₀ X p α) (j : I) :
    value v j (insert x (insert d (U.erase (f α)))) < v j (f j) := by
  have h := a.forced_top bd conf
  have path := a.reaches (a.two_classes bd conf) a.arm cls a.separate
  obtain ⟨i,right,rise⟩ := a.actual_release bd h.1 (h.2 _ a.yY)
  have ld : l ≠ d := (a.spare_eq bd conf) ▸ a.distinctLabels
  have gain := a.surge bd conf
  rw [offer_off _ (end_ne path (a.ps a.choice.toInventory))] at gain
  exact a.double_cut bd h.1 a.bD a.xD a.xb.symm a.lY ld a.yLne.symm path
    a.separate gain right rise j

/-- If α lies in the first class, the opposite-class P claimant
is forced by a physical test: install U and pad P with d. -/
theorem pad_left (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (cls : Parallel G₀ X p α) :
    ∃ i, value v i (offer s N U i) < value v i (N p) := by
  by_contra hn
  push Not at hn
  have h := a.forced_top bd conf
  obtain ⟨X,free,cover⟩ := a.placement a.hv a.floor a.choice.toInventory a.hu a.original a.fresh
  apply a.no
  apply append_free (q := p) a.hv X.unique free cover X.efx
  rw [offer_off _ (a.ps a.choice.toInventory),a.left_pair]
  intro i g hg
  have cost := (a.cost a.floor a.hu i).1 (f i) (a.mark i)
  have xd : d ≠ x := fun he => a.ps a.choice.toInventory
    (a.choice.unique _ _ _ (he.symm ▸ a.xin) a.pd)
  have yd : d ≠ y := fun he => a.ps a.choice.toInventory
    (a.choice.unique _ _ _ (he.symm ▸ a.yin) a.pd)
  rw [mem_insert,mem_insert,mem_singleton] at hg
  rcases hg with he|he|he
  · subst g
    rw [erase_insert (by simp [xd,yd]),← a.left_pair]
    exact hn _
  · subst g
    rw [erase_insert_of_ne xd,erase_insert (by simp [a.diff])]
    exact (value_mono_of_nonnegative v a.hv i
      (show ({d,y} : Finset G) ⊆ insert y (insert d (U.erase (f α))) by simp [insert_subset_iff])).trans
      ((a.first_cut h.1 (h.2 _ a.yY) i).le.trans cost)
  subst g
  rw [erase_insert_of_ne yd,erase_insert_of_ne a.diff,erase_singleton]
  exact (value_mono_of_nonnegative v a.hv i
    (show insert d (insert x ∅) ⊆ insert x (insert d (U.erase (f α))) by simp [insert_subset_iff])).trans
    ((a.third_cut bd conf cls i).le.trans cost)

theorem reserve_P (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X) :
    ∃ i, Arm v C U X i {x,y} ∧ ¬ Parallel G₀ X i α := by
  by_cases cls : Parallel G₀ X p α
  · have duet := a.two_classes bd conf
    obtain ⟨i,rise⟩ := a.pad_left bd conf cls
    have qout : ¬ Walk (edge v s N) q i := by
      intro path
      rw [offer_off _ (end_ne path (a.qs a.choice.toInventory))] at rise
      exact rise.not_ge (a.left_floor _ path)
    have ix := a.outside_X qout
    have is : Parallel G₀ X s i := by
      by_cases hi : i = s
      · subst i; exact a.stage.low.self a.chamber.hole
      apply a.far_class duet hi _ qout
      intro path
      rw [offer_off _ hi] at rise
      exact no_loop a.clear path ⟨hi,a.ps a.choice.toInventory,rise⟩
    have sep : ¬ Parallel G₀ X i α :=
      fun h => duet.apart (a.stage.low.trans a.arm cls
        (a.stage.low.trans ix h.symm is.symm))
    have bill := a.cost a.floor a.hu i
    rw [a.left_pair] at rise
    have charge : Covers v C U i {x,y} :=
      ⟨fun _ hg => (bill.1 _ hg).trans rise.le,fun _ hg => (bill.2 _ hg).trans rise.le⟩
    exact ⟨i,⟨ix,a.firstArm.pair,a.firstArm.apart,charge⟩,sep⟩
  exact ⟨p,a.firstArm,cls⟩

#print axioms far_class
#print axioms third_cut
#print axioms reserve_P
end Docket
end EFXNPlusFive.FreeHole
