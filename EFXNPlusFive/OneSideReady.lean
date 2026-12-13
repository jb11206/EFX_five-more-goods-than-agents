import EFXNPlusFive.OneSideShrink
import EFXNPlusFive.FreeTerminal

/-!
# One-sided original vacancy: from a real omitted singleton to Ready

QuietFor is used only for pairs and for a triple contained in the
original quartet. The bridge uses an original low pair inside D.
No assertion is made for an arbitrary unsupported triple.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops FreeHole MobileSide
open EFXNPlusFive.TwoFlexibleReduction (Blocked)

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C U Y : Finset G} {k h : G} {s u t r : I}
    {P Q D E Z : Finset I} {N W B : I → Finset G} {f : I → G}

namespace SideStart
variable (a : SideStart v C f D h P W s Q N)
include a

theorem floor : Floor v C s N := a.held.paid

theorem quiet (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X) :
    QuietFor v C s none := by
  intro k H X x hp
  have hk : k ∈ univ.biUnion (eligible v C) := by
    rw [a.old.paid.eligible_union]
    exact mem_sdiff.mpr ⟨mem_univ _,x.extra⟩
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hk
  exact pairs_exit x a.rank a.outside hv h8 ⟨i,(mem_eligible.mp hi).2⟩ no no4 hp

theorem quietU (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X)
    (hU : U ⊆ N s) : QuietFor v C s (some U) := by
  intro k H X x hp
  obtain ⟨u,hu,he,h3,hp⟩ := hp
  obtain ⟨b,hb,hq,hh,hx⟩ := a.low
  have hdis : Disjoint (N b) (X u) := by
    rw [he]
    exact disjoint_left.mpr fun {_} hi hj => a.choice.hole
      ((a.choice.unique b s _ hi (hU hj)) ▸ hq)
  obtain ⟨j,hj,hju,hs⟩ := original_support x a.rank.cut a.outside u
  exact triple_exit x a.rank a.old.paid.eligible_union a.other hv h8 no no4 hu
    (by rwa [he]) hp ⟨j,hj,hju,hs,u,hu,hju.symm,hdis⟩ hb hx hh

theorem ready (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X) :
    ∃ U r E B, Ready v C s N U r E B := by
  obtain ⟨i,hi,g,hg,hlt⟩ := a.wanted
  have h3 : ((N s).erase g).card = 3 := by rw [card_erase_of_mem hg,a.choice.quartet.1]
  exact ⟨_,a.choice.ready_for hv (a.quiet hv h8 no no4)
    (a.quietU hv h8 no no4 (erase_subset g (N s))) a.floor (erase_subset _ _) h3 ⟨i,hi,hlt⟩⟩

end SideStart

omit [Fintype G] [Fintype I] in
theorem held_of_ready (b : Ready v C s N U r E B) :
    Held v C s (E.erase s) B := by
  refine ⟨by rw [card_erase_of_mem b.first.1,b.three],notMem_erase _ _,?_,
    fun i hi => (b.paid i hi).1,b.unique⟩
  intro i hi hn
  exact b.bare _ (fun he => hn (mem_erase.mpr ⟨hi,he⟩))

theorem SideStart.support (a : SideStart v C f D h P W s Q N)
    (b : Ready v C s N U r E B) : Support v C D (B r) := by
  have hr : r ≠ s := b.distinct.symm
  have hid := ((held_of_ready b).inside a.rank.cut a.outside).1
    (mem_erase.mpr ⟨hr,b.second.1⟩)
  exact ⟨r,hid,(b.paid r hr).1⟩

/-- Only the exact crossing with both global top labels can block a
supported pair of triples. Its pure-plus-top seating is physical. -/
structure Crossing (v : I → G → ℝ) (C : Finset G) (f : I → G) (W : I → Finset G)
    (D Z : Finset I) (Y U : Finset G) : Prop extends Blocked v C f W Z Y U where
  miss : ¬ D ⊆ Z
  count : (univ.image f).card = 2
  partition : Y ∪ U = C \ univ.image f
  seats : Seats (withTop (eligible v C) f) Z (Z.biUnion (eligible v C) ∪ univ.image f)

theorem SideRank.cross (d : SideRank v C D f h)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (w : Blocked v C f W Z Y U) (hs : Support v C D Y ∨ Support v C D U) :
    Crossing v C f W D Z Y U := by
  have hm : ¬ D ⊆ Z := by
    intro hd
    rcases hs with ⟨i,hi,hg⟩ | ⟨i,hi,hg⟩
    · exact (w.low _ (hd hi)).1.not_ge (hg _ (d.tops.mem i))
    · exact (w.low _ (hd hi)).2.not_ge (hg _ (d.tops.mem i))
  obtain ⟨_,_,_,_,hf⟩ := d.cut.crossing w.gap hm
  have hs : univ.image f ⊆ C := image_subset_iff.mpr (fun i _ => d.tops.mem i)
  have hpart : Y ∪ U ⊆ C \ univ.image f := by
    intro x hx
    refine mem_sdiff.mpr ⟨union_subset w.left.2 w.right.2 hx,?_⟩
    rw [← hf]
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hx with hx | hx
    · exact (w.low _ hi).1.not_ge (single_le_sum (fun g _ => hv i g) hx)
    · exact (w.low _ hi).2.not_ge (single_le_sum (fun g _ => hv i g) hx)
  have h6 : (Y ∪ U).card = 6 := by rw [card_union_of_disjoint w.apart,w.left.1,w.right.1]
  have hcnt := card_le_card hpart
  rw [h6,card_sdiff_of_subset hs,h8] at hcnt
  have htwo : (univ.image f).card = 2 := by have := d.mixed; omega
  exact ⟨w,hm,htwo,eq_of_subset_of_card_le hpart (by rw [card_sdiff_of_subset hs,h8,htwo,h6]),
    d.cut.crossing_seats w.gap hm htwo d.disjoint (fun _ hy => d.proper _ hy.ne)⟩

/-- The two genuine alternatives after the first pair search. -/
theorem SideStart.split (a : SideStart v C f D h P W s Q N)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (generic : ∀ i, Function.Injective (value v i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (b : Ready v C s N U r E B) :
    (∃ Z, Terminal v C s N U r E B Z) ∨
      ∃ Z, Side (dualSlots v C s r B) s Z ∧ Crossing v C f W D Z (B s) (B r) := by
  obtain ⟨Z,side⟩ := b.cut hv a.floor no
  by_cases hr : r ∈ Z.erase s
  · exact Or.inl ⟨Z,b,side,hr⟩
  obtain ⟨i,hi,hlt⟩ := b.strict_pool hv generic
  obtain ⟨j,hj,hgt⟩ := b.wanted
  have w : Blocked v C f W Z (B s) (B r) := b.blocked hv a.rank.tops.mem a.rank.tops.price
    b.paid side hr ⟨i,(a.choice.floor i hi).trans_lt hlt⟩
      ⟨j,by rw [b.persistent]; exact (a.choice.floor j hj).trans_lt hgt⟩
  exact Or.inr ⟨Z,side,a.rank.cross hv h8 w (Or.inr (a.support b))⟩

theorem SideStart.terminal_many (a : SideStart v C f D h P W s Q N)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (generic : ∀ i, Function.Injective (value v i)) (many : 3 ≤ (univ.image f).card)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X) :
    ∃ U r E B Z, Terminal v C s N U r E B Z := by
  obtain ⟨U,r,E,B,b⟩ := a.ready hv h8 no no4
  rcases a.split hv h8 generic no b with ⟨Z,hz⟩ | ⟨Z,_,w⟩
  · exact ⟨U,r,E,B,Z,hz⟩
  · have := w.count; omega

#print axioms SideStart.quietU
#print axioms SideStart.ready
#print axioms SideRank.cross
#print axioms SideStart.terminal_many
end EFXNPlusFive.OneSide
