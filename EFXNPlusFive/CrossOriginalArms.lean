import EFXNPlusFive.CrossOriginal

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

theorem second_cut (bd : b ≠ d) (hc : c ∈ U) (high : v p y < v p c) (j : I) :
    value v j (insert b (insert d (U.erase c))) < v j (f j) := by
  obtain ⟨g,hg,gd,i,path,rise⟩ := a.release_path bd hc high
  have gy : g ≠ y := fun h => a.yL (h ▸ hg)
  have hy : g ∈ B s := by rw [a.new_pool]; exact mem_insert_of_mem hg
  exact a.double_cut bd hc a.xD a.bD a.xb hy gd gy .refl a.no_left
    (a.xcRise hc high) path rise j

theorem original_spare (bd : b ≠ d) (hc : c ∈ U) (high : v p y < v p c) : m = d := by
  rcases mem_insert.mp (a.dY bd) with he|he
  · have sub : ({b,l} : Finset G) ⊆ insert b (insert d (U.erase c)) := by rw [← he]; simp
    exact ((a.second_cut bd hc high α).not_ge
      ((a.secondArm.charge.1 (f α) (a.mark α)).trans
        (value_mono_of_nonnegative v a.hv α sub))).elim
  exact (mem_singleton.mp he).symm

theorem original_right (md : m = d) : N q = {b,l} := by
  have hd := a.nd
  have hld : d ≠ l := md ▸ a.distinctLabels.symm
  have hbd : d ≠ b := md ▸ a.bm.symm
  rw [← erase_insert hd,a.right_pool,md]
  ext g
  simp only [mem_erase,mem_insert,mem_singleton]
  grind

theorem actual_release (bd : b ≠ d) (hc : c ∈ U) (high : v p y < v p c) :
    ∃ i, Walk (edge v s N) q i ∧ value v i (N i) < value v i {y,l} := by
  obtain ⟨g,hg,gd,i,path,rise⟩ := a.release_path bd hc high
  have gl := (mem_insert.mp hg).resolve_right (fun h => gd
    ((mem_singleton.mp h).trans (a.original_spare bd hc high)))
  exact ⟨i,path,gl ▸ rise⟩

theorem l_above_x : v α x < v α l := by
  have hi := a.reject a.hv a.inside_arm a.secondArm.charge
    (show e ∉ Z.erase s from fun h => a.out (mem_of_mem_erase h))
  rw [a.new_pair,pair_price _ _ a.xb,pair_price _ _ a.bl] at hi
  linarith

theorem heavy_top (bd : b ≠ d) (hc : c ∈ U) (high : v p y < v p c)
    (heavy : ∃ u ∈ U, ∀ y ∈ B s, v α y < v α u) : f α = c := by
  have hs := a.second_cut bd hc high α
  have out : f α ∉ insert b (insert d (U.erase c)) := by
    intro h
    have hsub := singleton_subset_iff.mpr h
    have hle := value_mono_of_nonnegative v a.hv α hsub
    rw [value,sum_singleton] at hle
    exact hs.not_ge hle
  obtain ⟨u,hu,heavy⟩ := heavy
  have peak := a.top α u (a.stage.retained.2 hu)
  have nd : f α ≠ b := fun h => out (mem_insert.mpr (Or.inl h))
  have ny : f α ∉ B s := fun h => (heavy _ h).not_ge peak
  have nx : f α ≠ x := fun h => (a.l_above_x.trans (heavy _ a.lY)).not_ge (h ▸ peak)
  have ne : f α ∉ B e := by rw [a.new_pair]; simp [nd,nx]
  obtain ⟨i,hi⟩ := a.cover (f α)
  have hiE := (a.index hi).1 (a.mark α)
  rw [a.trio,mem_insert,mem_insert,mem_singleton] at hiE
  rcases hiE with rfl | rfl | rfl
  · exact (ne hi).elim
  · exact (ny hi).elim
  by_contra hn
  exact out (mem_insert_of_mem (mem_insert_of_mem
    (mem_erase.mpr ⟨hn,a.persistent ▸ hi⟩)))

local notation "S₀" => outerS v C U X
local notation "T₀" => X.biUnion (headS v C U)
local notation "G₀" => jGraph v C S₀ T₀

theorem apart : ¬ Parallel G₀ X p s :=
  fun h => not_parallel_of_low a.stage.enlarge a.chamber.active h.symm

/-- A third class would give two different labels at p, both
strictly better than y. Both would have to be the marked top at α. -/
theorem two_classes (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X) : Duet G₀ X p s := by
  by_contra more
  obtain ⟨u,hu,g,hg,ne,h₁,h₂⟩ := a.stage.two_heavy conf a.chamber.first a.chamber.hole a.apart more
  have heavy := a.stage.one_heavy conf a.arm
  exact ne ((a.heavy_top bd hu (h₁ y a.yY) heavy).symm.trans
    (a.heavy_top bd hg (h₂ y a.yY) heavy))

theorem forced_top (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X) :
    f α ∈ U ∧ ∀ g ∈ B s, v p g < v p (f α) := by
  obtain ⟨u,hu,heavy⟩ := a.stage.one_heavy conf a.chamber.first
  rw [a.heavy_top bd hu (heavy y a.yY) (a.stage.one_heavy conf a.arm)]
  exact ⟨hu,heavy⟩

theorem spare_eq (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X) : m = d :=
  a.original_spare bd (a.forced_top bd conf).1 ((a.forced_top bd conf).2 _ a.yY)

theorem residual_low (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (i : I) : value v i (U.erase (f α)) < v i (f i) := by
  have h := a.forced_top bd conf
  exact lt_of_le_of_lt (value_mono_of_nonnegative v a.hv i
    ((subset_insert d (U.erase (f α))).trans (subset_insert y _))) (a.first_cut h.1 (h.2 _ a.yY) i)

theorem unsupported (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X) (i : I) :
    ¬ Clears v C S₀ i (U.erase (f α)) :=
  fun h => (a.residual_low bd conf i).not_ge (h.1 _ (a.mark i))

#print axioms heavy_top
#print axioms two_classes
#print axioms unsupported
end Docket
end EFXNPlusFive.FreeHole
