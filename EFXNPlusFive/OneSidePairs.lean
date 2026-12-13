import EFXNPlusFive.OneSideCut

/-!
# Actual funded pairs and the one-sided support obstruction

All three vacant rows receive disjoint physical pairs. In particular the
conclusion is a paid 222 foundation on the same eight, not an assertion
that the foundation itself completes.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour Early

variable {I G : Type*} {v : I → G → ℝ} {C X Y : Finset G}
    {A P : Finset I} {a b z : I} {h : G} {f : I → G}

def Foundation (v : I → G → ℝ) (C : Finset G) : Prop :=
  ∃ P B, PaidThree v C P B ∧ ∀ i ∈ P, (B i).card = 2

structure FundedPair (v : I → G → ℝ) (C : Finset G) (i : I) (X : Finset G) : Prop where
  two : X.card = 2
  inside : X ⊆ C
  pays : ∀ g ∈ C, v i g ≤ value v i X

structure Tops (v : I → G → ℝ) (C : Finset G) (f : I → G) : Prop where
  mem : ∀ i, f i ∈ C
  price : ∀ i g, g ∈ C → v i g ≤ v i (f i)

variable [DecidableEq G]

theorem Tops.funds (top : Tops v C f) (hv : ∀ i g, 0 ≤ v i g)
    {i : I} {g : G} (hg : g ∈ C) (hne : f i ≠ g) :
    FundedPair v C i {f i,g} := by
  refine ⟨card_pair hne,insert_subset (top.mem _) (singleton_subset_iff.mpr hg),?_⟩
  intro x hx
  exact (top.price i x hx).trans
    (atom_below_whole hv le_rfl (mem_insert_self _ _))

theorem loose_label (hc : C.card = 8) (Q : Finset G) (hq : Q.card ≤ 7) :
    ∃ g ∈ C, g ∉ Q := by
  by_contra! hh
  have hs : C ⊆ Q := fun x hx => hh x hx
  have := card_le_card hs
  omega

variable [Fintype I] [Fintype G] [DecidableEq I]

theorem foundation_of_pairs (hv : ∀ i g, 0 ≤ v i g) (hp : P.card = 3)
    (hs : Seats (eligible v C) (univ \ P) (univ \ C))
    (T : I → Finset G) (ht : ∀ j ∈ P, FundedPair v C j (T j))
    (hdis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (T i) (T j)) :
    Foundation v C := by
  obtain ⟨r,rinj,hel,him⟩ := hs
  let idx (i : I) (hi : i ∉ P) : ↥(univ \ P) := ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  let B (i : I) := if hi : i ∈ P then T i else {r (idx i hi)}
  have hon (i) (hi : i ∈ P) : B i = T i := dite_eq_left hi
  have hoff (i) (hi : i ∉ P) : B i = {r (idx i hi)} := dite_eq_right hi
  have hbare (i) (hi : i ∉ P) : ∃ g, g ∉ C ∧ B i = {g} :=
    ⟨r (idx i hi),(mem_eligible.mp (hel (idx i hi))).1,hoff i hi⟩
  have hpaid (i g) (hg : g ∈ C) : v i g ≤ value v i (B i) := by
    by_cases hi : i ∈ P
    · rw [hon i hi]; exact (ht i hi).pays g hg
    · rw [hoff i hi]
      simpa only [value,sum_singleton] using (mem_eligible.mp (hel (idx i hi))).2 g hg
  have hcore (i g) (hg : g ∈ B i) : g ∈ C ↔ i ∈ P := by
    constructor
    · intro hgc
      by_contra hi
      obtain ⟨x,hx,he⟩ := hbare i hi
      rw [he,mem_singleton] at hg
      exact hx (hg ▸ hgc)
    · intro hi
      rw [hon i hi] at hg
      exact (ht i hi).inside hg
  have huni (i j g) (hi : g ∈ B i) (hj : g ∈ B j) : i = j := by
    by_cases hgc : g ∈ C
    · have hip := (hcore i g hi).mp hgc
      have hjp := (hcore j g hj).mp hgc
      rw [hon i hip] at hi
      rw [hon j hjp] at hj
      by_contra hne
      exact disjoint_left.mp (hdis i hip j hjp hne) hi hj
    · have hip : i ∉ P := fun h => hgc ((hcore i g hi).mpr h)
      have hjp : j ∉ P := fun h => hgc ((hcore j g hj).mpr h)
      rw [hoff i hip,mem_singleton] at hi
      rw [hoff j hjp,mem_singleton] at hj
      exact congrArg Subtype.val (rinj (hi.symm.trans hj))
  have hcov (g) (hg : g ∉ C) : ∃ i, g ∈ B i := by
    have hm : g ∈ (univ \ P).attach.image r := by
      rw [him]
      exact mem_sdiff.mpr ⟨mem_univ _,hg⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have hi := (mem_sdiff.mp i.2).2
    exact ⟨i.1,by rw [hoff i.1 hi]; exact mem_singleton_self _⟩
  have htwo (i) (hi : i ∈ P) : (B i).card = 2 := by
    rw [hon i hi]; exact (ht i hi).two
  have hsub (i) (hi : i ∈ P) : B i ⊆ C := by
    rw [hon i hi]; exact (ht i hi).inside
  refine ⟨P,B,⟨hp,fun i hi => ⟨(htwo i hi).ge,hsub i hi⟩,
    hbare,hcov,huni,hpaid,?_⟩,htwo⟩
  intro _ i j
  by_cases hj : j ∈ P
  · exact covers_of_atoms hv (htwo j hj).le (fun a ha => hpaid i a (hsub j hj ha))
  · obtain ⟨g,_,he⟩ := hbare j hj
    exact covers_of_bare hv i (B i) (by rw [he,card_singleton])

theorem three_pairs (hv : ∀ i g, 0 ≤ v i g)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hs : Seats (eligible v C) (univ \ {a,b,z}) (univ \ C))
    {Z : Finset G} (hx : FundedPair v C a X) (hy : FundedPair v C b Y)
    (hz : FundedPair v C z Z) (hxy : Disjoint X Y)
    (hxz : Disjoint X Z) (hyz : Disjoint Y Z) : Foundation v C := by
  let T (i : I) := if i = a then X else if i = b then Y else Z
  have ta : T a = X := ite_eq_left rfl
  have tb : T b = Y := by simp [T,hab.symm]
  have tz : T z = Z := by simp only [T,ite_eq_right haz.symm,ite_eq_right hbz.symm]
  refine foundation_of_pairs hv (card_eq_three.mpr ⟨a,b,z,hab,haz,hbz,rfl⟩) hs T ?_ ?_
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rwa [ta]
    · rwa [tb]
    · rwa [tz]
  · intro i hi j hj hne
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    all_goals first | exact (hne rfl).elim | rw [ta,tb]; exact hxy |
      rw [ta,tz]; exact hxz | rw [tb,ta]; exact hxy.symm |
      rw [tb,tz]; exact hyz | rw [tz,ta]; exact hxz.symm |
      rw [tz,tb]; exact hyz.symm

namespace Cut
variable (c : Cut (eligible v C) f A h)
include c

theorem h_mem (top : Tops v C f) : h ∈ C := by
  obtain ⟨i,hi⟩ := c.nonempty
  rw [← c.top i hi]
  exact top.mem i

/-- Opposite-side disjoint support immediately creates a foundation.
The third vacancy is funded by h plus an unused physical good. -/
theorem foundation (hv : ∀ i g, 0 ≤ v i g) (hc : C.card = 8)
    (top : Tops v C f) (hU : univ.biUnion (eligible v C) = univ \ C)
    (ha : a ∈ A) (hb : b ∉ A) (hx : FundedPair v C a X) (hy : FundedPair v C b Y)
    (hxh : h ∉ X) (hyh : h ∉ Y) (hxy : Disjoint X Y) : Foundation v C := by
  obtain ⟨z,hz,hza,hs⟩ := c.expose ha hb
  rw [hU] at hs
  have hu := card_union_le X Y
  have hi := card_insert_le h (X ∪ Y)
  obtain ⟨g,hg,hgQ⟩ := loose_label hc (insert h (X ∪ Y))
    (by have := hx.two; have := hy.two; omega)
  simp only [mem_insert,mem_union,not_or] at hgQ
  have hzpair := top.funds hv (i := z) hg (by rw [c.top z hz]; exact (Ne.symm hgQ.1))
  rw [c.top z hz] at hzpair
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  have hbz : b ≠ z := fun e => hb (e.symm ▸ hz)
  refine three_pairs hv hab hza.symm hbz hs hx hy hzpair hxy ?_ ?_
  · exact disjoint_left.mpr (fun x hm hx' => (mem_insert.mp hx').elim
      (fun e => hxh (e ▸ hm)) (fun hxg => hgQ.2.1 (mem_singleton.mp hxg ▸ hm)))
  · exact disjoint_left.mpr (fun x hm hx' => (mem_insert.mp hx').elim
      (fun e => hyh (e ▸ hm)) (fun hxg => hgQ.2.2 (mem_singleton.mp hxg ▸ hm)))

/-- [741],[763]: on the no-foundation side every funded h-free pair on A
contains every actual exterior top other than h. -/
theorem all_tops_in_pair (hv : ∀ i g, 0 ≤ v i g) (hc : C.card = 8)
    (top : Tops v C f) (hU : univ.biUnion (eligible v C) = univ \ C)
    (hn : ¬ Foundation v C) (ha : a ∈ A) (hx : FundedPair v C a X) (hxh : h ∉ X) :
    univ.image f \ {h} ⊆ X := by
  intro k hk
  obtain ⟨hm,hne⟩ := mem_sdiff.mp hk
  obtain ⟨b,_,rfl⟩ := mem_image.mp hm
  have hbh : f b ≠ h := fun e => hne (mem_singleton.mpr e)
  have hb : b ∉ A := fun hba => hbh (c.top b hba)
  by_contra hxk
  have hi := card_insert_le (f b) (insert h X)
  have hi' := card_insert_le h X
  obtain ⟨g,hg,hgQ⟩ := loose_label hc (insert (f b) (insert h X))
    (by have := hx.two; omega)
  simp only [mem_insert,not_or] at hgQ
  have hy := top.funds hv (i := b) hg (Ne.symm hgQ.1)
  refine hn (c.foundation hv hc top hU ha hb hx hy hxh ?_ ?_)
  · simp only [mem_insert,mem_singleton,not_or]
    exact ⟨hbh.symm,(Ne.symm hgQ.2.1)⟩
  · exact disjoint_left.mpr (fun x hm hx' => (mem_insert.mp hx').elim
      (fun e => hxk (e ▸ hm)) (fun hxg => hgQ.2.2 (mem_singleton.mp hxg ▸ hm)))

/-- [771]: every exterior low pair must meet each funded low inside pair
when no foundation exists. This tests physical support at arbitrary rows. -/
theorem cross_low (hv : ∀ i g, 0 ≤ v i g) (hc : C.card = 8)
    (top : Tops v C f) (hU : univ.biUnion (eligible v C) = univ \ C)
    (hn : ¬ Foundation v C) (ha : a ∈ A) (hb : b ∉ A)
    (hx : FundedPair v C a X) (hy : FundedPair v C b Y)
    (hxh : h ∉ X) (hyh : h ∉ Y) : ¬ Disjoint X Y :=
  fun hd => hn (c.foundation hv hc top hU ha hb hx hy hxh hyh hd)
end Cut

#print axioms foundation_of_pairs
#print axioms Cut.foundation
#print axioms Cut.all_tops_in_pair
end EFXNPlusFive.OneSide
