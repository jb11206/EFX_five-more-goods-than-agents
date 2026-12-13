import EFXNPlusFive.OneSideReady
import EFXNPlusFive.TerminalLift

/-!
# Retaining the actual exterior and lifting from a persistent triple

At the original exterior vacancy the occupied exterior labels are the
same before and after creating the persistent triple. Replacing only
the exterior would otherwise improve the chosen two-pair placement.
This fixes an apparent ambiguity in the witness for the final release:
even if no path history is supplied, its old witness must be inside D.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops FreeHole MobileSide

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C U J : Finset G} {h : G} {s r : I} {g : G}
    {P Q D E Z : Finset I} {N W B : I → Finset G} {f : I → G}

theorem Held.outside_iff (x : Held v C s (E.erase s) B)
    (a : Active C E B) (c : Cut (eligible v C) f D h) (hs : s ∈ E) (ho : s ∉ D)
    {i : I} (hg : g ∈ B i) :
    i ≠ s ∧ i ∉ D ↔ g ∉ C ∧ g ∉ D.biUnion (eligible v C) := by
  obtain ⟨hq,he⟩ := x.inside c ho
  constructor
  · rintro ⟨his,hid⟩
    refine ⟨fun hc => hid (hq (mem_erase.mpr ⟨his,(a.index hg).1 hc⟩)),?_⟩
    rw [← he]
    intro hm
    obtain ⟨j,hj,hjg⟩ := mem_biUnion.mp hm
    exact hid ((x.unique _ _ g hjg hg) ▸ (mem_sdiff.mp hj).1)
  · rintro ⟨hc,hn⟩
    have hi : i ∉ E := fun h => hc (a.inside _ h hg)
    exact ⟨fun e => hi (e.symm ▸ hs),fun hid => hn (by
      rw [← he]
      exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hid,fun h => hi (mem_of_mem_erase h)⟩,hg⟩)⟩

namespace SideStart
variable (a : SideStart v C f D h P W s Q N)
include a

theorem outside_price (b : Ready v C s N U r E B) {i} (hi : i ≠ s) (hd : i ∉ D) :
    value v i (B i) ≤ value v i (N i) := by
  let O (i) := i ≠ s ∧ i ∉ D
  let X (i) := if O i then B i else N i
  have outB {i g} (hg : g ∈ B i) : O i ↔ g ∉ C ∧ g ∉ D.biUnion (eligible v C) :=
    (held_of_ready b).outside_iff b.toActive a.rank.cut b.first.1 a.outside hg
  have outN {i g} (hg : g ∈ N i) : O i ↔ g ∉ C ∧ g ∉ D.biUnion (eligible v C) := by
    have hx : Held v C s ((insert s Q).erase s) N := by
      rw [erase_insert a.choice.hole]; exact a.held
    exact hx.outside_iff a.choice.toInventory.active a.rank.cut
      (mem_insert_self _ _) a.outside hg
  have xin (j) (hj : ¬ O j) : X j = N j := ite_eq_right hj
  have xout (j) (hj : O j) : X j = B j := ite_eq_left hj
  have xs : X s = N s := xin _ (fun h => h.1 rfl)
  have hcross (j l) (hj : ¬ O j) (hl : O l) (g : G)
      (hg : g ∈ X j) (hg' : g ∈ X l) : False := by
    rw [xin j hj] at hg
    rw [xout l hl] at hg'
    exact hj ((outN hg).2 ((outB hg').1 hl))
  have hkeep (j) (hj : j ≠ s) : value v j (N j) ≤ value v j (X j) := by
    by_cases ho : O j
    · rw [xout j ho]; exact b.gain.1 _ hj
    · rw [xin j ho]
  have qual : Qualified v C W s Q X := by
    refine ⟨⟨a.choice.two,a.choice.hole,by rw [xs]; exact a.choice.quartet,?_,?_,?_,?_⟩,
      by rw [xs]; exact a.choice.witness,fun j hj => (a.choice.floor j hj).trans (hkeep j hj)⟩
    · intro j hj
      rw [xin j (fun ho => ho.2 (a.inside.1 hj))]
      exact a.choice.pair j hj
    · intro j hj hq
      by_cases ho : O j
      · rw [xout j ho]
        exact b.bare j (fun he => ho.2 (((held_of_ready b).inside a.rank.cut a.outside).1
          (mem_erase.mpr ⟨hj,he⟩)))
      · rw [xin j ho]; exact a.choice.bare j hj hq
    · intro g
      obtain ⟨j,hj⟩ := a.choice.cover g
      by_cases ho : O j
      · obtain ⟨l,hl⟩ := b.cover g
        exact ⟨l,by rw [xout l ((outB hl).2 ((outN hj).1 ho))]; exact hl⟩
      · exact ⟨j,by rw [xin j ho]; exact hj⟩
    · intro j l g hj hl
      by_cases jo : O j <;> by_cases lo : O l
      · rw [xout j jo] at hj; rw [xout l lo] at hl
        exact b.unique j l g hj hl
      · exact (hcross l j lo jo g hl hj).elim
      · exact (hcross j l jo lo g hj hl).elim
      · rw [xin j jo] at hj; rw [xin l lo] at hl
        exact a.choice.unique j l g hj hl
  by_contra! hgt
  exact a.choice.no_improve qual hkeep hi (by rw [xout i ⟨hi,hd⟩]; exact hgt)

/-- Both triples have witnesses in D. The released pair itself has
an old witness in D even when the last omission was a fresh sale. -/
theorem released_inside (b : Ready v C s N U r E B)
    (generic : ∀ i, Function.Injective (value v i)) :
    ∃ J ⊆ B s, J.card = 2 ∧ ∃ i ∈ D, value v i (N i) ≤ value v i J := by
  obtain ⟨J,hJ,h2,⟨i,hi,hp⟩,hbuy⟩ := b.release
  refine ⟨J,hJ,h2,i,?_ ,hp⟩
  by_contra hout
  have eq := generic i (le_antisymm hp ((hbuy _ hi).trans (a.outside_price b hi hout)))
  obtain ⟨g,_,he⟩ := a.choice.bare i hi (fun hq => hout (a.inside.1 hq))
  rw [← eq,he,card_singleton] at h2
  contradiction

theorem released_support (b : Ready v C s N U r E B)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i)) :
    Support v C D (B s) := by
  obtain ⟨J,hJ,_,i,hi,hp⟩ := a.released_inside b generic
  have hne : i ≠ s := fun e => a.outside (e ▸ hi)
  exact ⟨i,hi,fun g hg => ((a.floor i hne g hg).trans hp).trans
    (value_mono_of_nonnegative v hv i hJ)⟩

theorem escape (b : Terminal v C s N U r E B Z) (hv : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) : ∃ e ∈ E, e ∉ Z := by
  apply b.escape hv a.floor a.choice.toInventory a.choice.clear
    a.rank.tops.mem a.rank.tops.price _ no
  intro Y _ _ hY
  have hm : ¬ D ⊆ Y := by
    intro hd
    obtain ⟨i,hi,hp⟩ := a.support b.toReady
    rw [b.persistent] at hp
    exact notMem_erase _ _ (hY i (hd hi) s (by rwa [offer_here]))
  exact ⟨a.rank.proper Y (by rintro rfl; exact hm (subset_univ _)),a.rank.augment hm⟩

end SideStart

#print axioms SideStart.outside_price
#print axioms SideStart.released_support
#print axioms SideStart.escape
end EFXNPlusFive.OneSide
