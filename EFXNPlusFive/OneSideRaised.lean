import EFXNPlusFive.OneSideMobile

/-!
# Mixed-floor mounts and a raised singleton

A three-packet arrangement can retain an arbitrary lower receipt bound
in addition to the active atoms. In the mobile application it is the
price of the single missing label; in a capped return it can be the
old receipt on only one side.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour Early

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C X Y Z : Finset G} {k h : G} {a b z : I}
    {P D A : Finset I} {T B : I → Finset G} {f : I → G} {p : I → ℝ}

noncomputable def raised (v : I → G → ℝ) (C : Finset G) (p : I → ℝ) (i : I) :=
  (eligible v C i).filter (fun g => p i ≤ v i g)

omit [Fintype I] [DecidableEq I] [DecidableEq G] in
theorem mem_raised {i : I} {g : G} :
    g ∈ raised v C p i ↔ g ∈ eligible v C i ∧ p i ≤ v i g := mem_filter

/-- The active receipts and the retaining floor in the result refer
to the same physical assignment. -/
structure Mounted (v : I → G → ℝ) (C : Finset G) (p : I → ℝ)
    (P : Finset I) (T B : I → Finset G) : Prop where
  paid : PaidThree v C P B
  active : ∀ i ∈ P, B i = T i
  bound : ∀ i, p i ≤ value v i (B i)

theorem mount (hv : ∀ i g, 0 ≤ v i g) (hp : P.card = 3)
    (hs : Seats (raised v C p) (univ \ P) (univ \ C)) (T : I → Finset G)
    (ht : ∀ i ∈ P, 2 ≤ (T i).card ∧ T i ⊆ C ∧
      (∀ g ∈ C, v i g ≤ value v i (T i)) ∧ p i ≤ value v i (T i))
    (hdis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (T i) (T j))
    (hcover : ∀ i j, j ∈ P → ∀ D, (∀ g ∈ C, v i g ≤ value v i D) →
      p i ≤ value v i D → Covers v i D (T j)) :
    ∃ B, Mounted v C p P T B := by
  obtain ⟨r,rinj,hel,him⟩ := hs
  let idx (i : I) (hi : i ∉ P) : ↥(univ \ P) := ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  let B (i : I) := if hi : i ∈ P then T i else {r (idx i hi)}
  have hon (i) (hi : i ∈ P) : B i = T i := dite_eq_left hi
  have hoff (i) (hi : i ∉ P) : B i = {r (idx i hi)} := dite_eq_right hi
  have hbare (i) (hi : i ∉ P) : ∃ g, g ∉ C ∧ B i = {g} :=
    ⟨r (idx i hi),(mem_eligible.mp (mem_raised.mp (hel (idx i hi))).1).1,hoff i hi⟩
  have hpaid (i g) (hg : g ∈ C) : v i g ≤ value v i (B i) := by
    by_cases hi : i ∈ P
    · rw [hon i hi]; exact (ht i hi).2.2.1 g hg
    · rw [hoff i hi]
      simpa only [value,sum_singleton] using (mem_eligible.mp (mem_raised.mp (hel (idx i hi))).1).2 g hg
  have hcore (i g) (hg : g ∈ B i) : g ∈ C ↔ i ∈ P := by
    constructor
    · intro hgc
      by_contra hi
      obtain ⟨x,hx,he⟩ := hbare i hi
      rw [he,mem_singleton] at hg
      exact hx (hg ▸ hgc)
    · intro hi
      rw [hon i hi] at hg
      exact (ht i hi).2.1 hg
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
  have hbound (i) : p i ≤ value v i (B i) := by
    by_cases hi : i ∈ P
    · rw [hon i hi]; exact (ht i hi).2.2.2
    · rw [hoff i hi]
      simpa only [value,sum_singleton] using (mem_raised.mp (hel (idx i hi))).2
  refine ⟨B,⟨hp,?_,hbare,hcov,huni,hpaid,?_⟩,hon,hbound⟩
  · intro i hi
    rw [hon i hi]
    exact ⟨(ht i hi).1,(ht i hi).2.1⟩
  · let inst := (inferInstance : DecidableEq G)
    intro inst'
    have he : inst' = inst := Subsingleton.elim _ _
    subst inst'
    intro i j
    by_cases hj : j ∈ P
    · rw [hon j hj]
      exact hcover i j hj _ (hpaid i) (hbound i)
    · obtain ⟨g,_,hg⟩ := hbare j hj
      exact covers_of_bare hv i _ (by rw [hg,card_singleton])

theorem pair_mount (hv : ∀ i g, 0 ≤ v i g) (hp : P.card = 3)
    (hs : Seats (raised v C p) (univ \ P) (univ \ C))
    (T : I → Finset G) (ht : ∀ j ∈ P, FundedPair v C j (T j) ∧ p j ≤ value v j (T j))
    (hdis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (T i) (T j)) :
    ∃ B, Mounted v C p P T B ∧ ∀ j ∈ P, (B j).card = 2 := by
  obtain ⟨B,w⟩ := mount hv hp hs T
    (fun i hi => ⟨(ht i hi).1.two.ge,(ht i hi).1.inside,(ht i hi).1.pays,(ht i hi).2⟩)
    hdis (fun _ j hj _ hpay _ => covers_of_atoms hv (ht j hj).1.two.le
      (fun x hx => hpay _ ((ht j hj).1.inside hx)))
  exact ⟨B,w,fun j hj => by rw [w.active j hj]; exact (ht j hj).1.two⟩

def tri (a b : I) (X Y Z : Finset G) (i : I) :=
  if i = a then X else if i = b then Y else Z

theorem three_mount (hv : ∀ i g, 0 ≤ v i g)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hs : Seats (raised v C p) (univ \ {a,b,z}) (univ \ C))
    (hx : FundedPair v C a X) (hy : FundedPair v C b Y)
    (hz : FundedPair v C z Z) (hxy : Disjoint X Y)
    (hxz : Disjoint X Z) (hyz : Disjoint Y Z)
    (hpx : p a ≤ value v a X) (hpy : p b ≤ value v b Y) (hpz : p z ≤ value v z Z) :
    ∃ B, Mounted v C p {a,b,z} (tri a b X Y Z) B ∧ ∀ i ∈ ({a,b,z} : Finset I), (B i).card = 2 := by
  let T := tri a b X Y Z
  have ta : T a = X := ite_eq_left rfl
  have tb : T b = Y := by simp [T,tri,hab.symm]
  have tz : T z = Z := by simp only [T,tri,ite_eq_right haz.symm,ite_eq_right hbz.symm]
  refine pair_mount hv (card_eq_three.mpr ⟨a,b,z,hab,haz,hbz,rfl⟩) hs T ?_ ?_
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [ta]; exact ⟨hx,hpx⟩
    · rw [tb]; exact ⟨hy,hpy⟩
    · rw [tz]; exact ⟨hz,hpz⟩
  · intro i hi j hj hne
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    all_goals first | exact (hne rfl).elim | rw [ta,tb]; exact hxy |
      rw [ta,tz]; exact hxz | rw [tb,ta]; exact hxy.symm |
      rw [tb,tz]; exact hyz | rw [tz,ta]; exact hxz.symm |
      rw [tz,tb]; exact hyz.symm

omit [Fintype G] [Fintype I] in
/-- The formerly missing label k is, in fact, a bare source in this actual
arrangement. There is a physical C atom left to append to it. -/
theorem Mounted.four (w : Mounted v C (fun i => v i k) P T B)
    (hv : ∀ i g, 0 ≤ v i g) (hc : C.card = 8)
    (hp : ∀ j ∈ P, (B j).card = 2) (hk : k ∉ C) :
    ∃ C' P' B', PaidFour v C' P' B' := by
  have hd : (↑P : Set I).PairwiseDisjoint B :=
    fun _ _ _ _ hij => disjoint_left.mpr fun {_} hi hj => hij (w.paid.unique _ _ _ hi hj)
  have hcard : (P.biUnion B).card ≤ 7 := by
    rw [card_biUnion hd,sum_eq_card_nsmul hp,w.paid.three]
    decide
  obtain ⟨g,hg,hgn⟩ := loose_label hc _ hcard
  have hfree (i) : g ∉ B i := by
    intro hm
    by_cases hi : i ∈ P
    · exact hgn (mem_biUnion.mpr ⟨i,hi,hm⟩)
    obtain ⟨x,hx,he⟩ := w.paid.bare i hi
    rw [he,mem_singleton] at hm
    exact hx (hm ▸ hg)
  obtain ⟨s,hs⟩ := w.paid.outside k hk
  have hsp : s ∉ P := fun h => hk ((w.paid.active _ h).2 hs)
  obtain ⟨x,_,he⟩ := w.paid.bare _ hsp
  rw [he,mem_singleton] at hs
  have hw (i) : value v i (B s) ≤ value v i (B i) := by simpa [he,← hs,value] using w.bound i
  obtain ⟨_,_,B',hb⟩ := w.paid.bare_exit_of_three_pairs hv hp hg hfree hsp hw
  exact ⟨_,_,B',hb⟩


/-- Retain one real exterior paid pair. On the inside expose the
witness of a disjoint noncentral pair and give the other vacancy h. -/
theorem Cut.promote (c : Cut (eligible v C) f D h)
    (top : Tops v C f) (hu : univ.biUnion (eligible v C) = univ \ C)
    (hv : ∀ i g, 0 ≤ v i g) (hc : C.card = 8) (hk : k ∉ C)
    (hlo : ∀ i ∈ D, v i k < v i (f i))
    (ha : a ∈ D) (hb : b ∉ D)
    (hx : FundedPair v C a X) (hy : FundedPair v C b Y)
    (hxh : h ∉ X) (hyh : h ∉ Y) (hxy : Disjoint X Y)
    (hpy : v b k ≤ value v b Y)
    (hout : Seats (raised v C (fun i => v i k)) ((univ \ D).erase b)
      ((univ \ C) \ D.biUnion (eligible v C))) :
    ∃ C' P' B', PaidFour v C' P' B' := by
  obtain ⟨z,hz,r,hr,hel,him⟩ := c.inner_seating ha
  obtain ⟨hza,hz⟩ := mem_erase.mp hz
  have hin : Seats (raised v C (fun i => v i k)) ((D.erase a).erase z)
      (D.biUnion (eligible v C)) := by
    refine ⟨r,hr,fun i => mem_raised.mpr ⟨hel i,?_⟩,him⟩
    exact (hlo i (mem_of_mem_erase (mem_of_mem_erase i.2))).le.trans
      ((mem_eligible.mp (hel i)).2 _ (top.mem _))
  have hdis : Disjoint ((D.erase a).erase z) ((univ \ D).erase b) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp (mem_of_mem_erase hj)).2 (mem_of_mem_erase (mem_of_mem_erase hi))
  have hd : Disjoint (D.biUnion (eligible v C)) ((univ \ C) \ D.biUnion (eligible v C)) :=
    disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  have hs := join_seats hin hout hdis hd
  have hrows : (D.erase a).erase z ∪ (univ \ D).erase b = univ \ {a,b,z} := by
    ext i
    simp only [mem_union,mem_erase,mem_sdiff,mem_univ,mem_insert,mem_singleton]
    grind
  have hsub := biUnion_subset_biUnion_of_subset_left (eligible v C) (subset_univ D)
  rw [hu] at hsub
  rw [hrows,union_comm (D.biUnion (eligible v C)),sdiff_union_of_subset hsub] at hs
  have hi := card_insert_le h (X ∪ Y)
  have hj := card_union_le X Y
  obtain ⟨g,hg,hgQ⟩ := loose_label hc (insert h (X ∪ Y))
    (by have := hx.two; have := hy.two; omega)
  simp only [mem_insert,mem_union,not_or] at hgQ
  have hzpair := top.funds hv (i := z) hg (by rw [c.top z hz]; exact (Ne.symm hgQ.1))
  rw [c.top z hz] at hzpair
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  have hbz : b ≠ z := fun e => hb (e.symm ▸ hz)
  have hxz : Disjoint X {h,g} := disjoint_left.mpr (fun x hm hx' => (mem_insert.mp hx').elim
    (fun e => hxh (e ▸ hm)) (fun hxg => hgQ.2.1 (mem_singleton.mp hxg ▸ hm)))
  have hyz : Disjoint Y {h,g} := disjoint_left.mpr (fun x hm hx' => (mem_insert.mp hx').elim
    (fun e => hyh (e ▸ hm)) (fun hxg => hgQ.2.2 (mem_singleton.mp hxg ▸ hm)))
  obtain ⟨_,w,hp⟩ := three_mount hv hab hza.symm hbz hs hx hy hzpair hxy hxz hyz
    ((hlo a ha).le.trans (hx.pays _ (top.mem a))) hpy
    ((hlo z hz).le.trans (hzpair.pays _ (top.mem z)))
  exact w.four hv hc hp hk

#print axioms mount
#print axioms three_mount
#print axioms Mounted.four
#print axioms Cut.promote
end EFXNPlusFive.OneSide
