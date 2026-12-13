import EFXNPlusFive.OneSideMixedSplit

/-!
# Physical rematching at the retained exterior prices

Keep the old price on every exterior row and only the pure floor on
the two inner zones. Paths never take a label from either inner zone.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops
open EFXNPlusFive.TwoFlexibleReduction (edge bare_wanted)

structure Scene (I G : Type*) [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] where
  v : I → G → ℝ
  C : Finset G
  f : I → G
  W : I → Finset G
  P : Finset I
  D : Finset I
  Z : Finset I
  Y : Finset G
  U : Finset G
  R : Finset I
  t : I
  b : I → G
  X : Finset I
  M : Finset I
  h : G
  k : G
  nn : ∀ i g, 0 ≤ v i g
  generic : ∀ i, Function.Injective (value v i)
  eight : C.card = 8
  no : ¬∃ a, IsEFX v a
  no4 : ¬∃ D P' X, PaidFour v D P' X
  top : Tops v C f
  prior : Cap222 v C (C \ univ.image f) P W
  data : Counter v C f W D Z Y U R t b
  zones : Zones (eligible v C) f Z X M h k
  sub : W t ⊆ Y
  pair : (W t).card = 2

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]

namespace Scene
variable (s : Scene I G) {q m i : I} {g : G}

noncomputable def retain (i : I) := if i ∈ s.Z then s.v i (s.f i) else value s.v i (s.W i)
def L := s.C \ univ.image s.f
noncomputable def N := eligible s.v s.C
noncomputable def S := s.Z.biUnion s.N
noncomputable def A := s.X.biUnion s.N
noncomputable def B := s.S \ s.A
noncomputable def K := (univ \ s.C) \ s.S
noncomputable def E := raised s.v s.C s.retain

theorem out : s.t ∉ s.Z := s.data.ticket.outside
theorem XZ : s.X ⊆ s.Z := s.zones.partition ▸ subset_union_left
theorem MZ : s.M ⊆ s.Z := s.zones.partition ▸ subset_union_right
theorem kRow : ∃ p ∈ s.M, s.f p = s.k := s.zones.second
theorem inside (hi : i ∈ s.Z) : s.retain i = s.v i (s.f i) := ite_eq_left hi
theorem outside (hi : i ∉ s.Z) : s.retain i = value s.v i (s.W i) := ite_eq_right hi
theorem pays (i : I) (g : G) (hg : g ∈ s.C) : s.v i g ≤ s.retain i := by
  by_cases hi : i ∈ s.Z
  · rw [s.inside hi]; exact s.top.price _ _ hg
  rw [s.outside hi]; exact s.prior.paid.paid _ _ hg

theorem inner_seats {D : Finset I} {Q : Finset G} (hd : D ⊆ s.Z) (hs : Seats s.N D Q) :
    Seats s.E D Q := by
  obtain ⟨e,he,hne,him⟩ := hs
  refine ⟨e,he,fun i => mem_raised.mpr ⟨hne i,?_⟩,him⟩
  rw [s.inside (hd i.2)]
  exact (mem_eligible.mp (hne i)).2 _ (s.top.mem _)

theorem left (hq : q ∈ s.X) : Seats s.E (s.X.erase q) s.A :=
  s.inner_seats ((erase_subset _ _).trans s.XZ) (s.zones.left _ hq)

theorem right (hm : m ∈ s.M) : Seats s.E (s.M.erase m) s.B :=
  s.inner_seats ((erase_subset _ _).trans s.MZ) (s.zones.right _ hm)

theorem outside_route (hi : i ∉ s.Z) :
    ∃ σ : Equiv.Perm I, σ i = s.t ∧ (∀ j ∈ s.Z, σ j = j) ∧
      ∀ j, j ≠ i → value s.v j (s.W j) ≤ value s.v j (s.W (σ j)) := by
  let H (j l : I) := j ∉ s.Z ∧ l ∉ s.Z ∧ edge s.v s.W j l
  have hc : Quartet.Clear H := by
    intro T ht
    obtain ⟨a,ha,hfree⟩ := s.prior.clear T ht
    exact ⟨a,ha,fun j hj e => hfree _ hj e.2.2⟩
  obtain ⟨r,hs,path⟩ := Quartet.source_path hc i
  have hr : r ∉ s.Z := by
    have hkeep (x : I) (p : Quartet.Walk H r x) : x ∉ s.Z → r ∉ s.Z := by
      induction p with
      | refl => exact id
      | tail _ e ih => exact fun _ => ih e.1
    exact hkeep _ path hi
  have hrt : r = s.t := by
    by_contra hn
    have he := s.data.ticket.old _ hr hn
    obtain ⟨j,hj⟩ := bare_wanted s.prior.paid s.nn s.eight s.no s.no4 he
    by_cases hz : j ∈ s.Z
    · obtain ⟨g,hg,hg'⟩ := s.data.ticket.reject _ hz _ hr hn
      have hlt : value s.v j (s.W j) < s.v j (s.b r) := by
        simpa [edge,he,value] using hj
      exact (s.prior.paid.paid _ _ hg).not_gt (hlt.trans hg')
    exact hs j ⟨hz,hr,hj⟩
  obtain ⟨σ,hσ⟩ := Quartet.route hc path
  refine ⟨σ,hσ.endslot.trans hrt,?_,?_⟩
  · intro j hj
    exact (hσ.loose j (fun e => hi (e ▸ hj))).resolve_right (fun h => h.1 hj)
  · intro j hj
    rcases hσ.loose _ hj with he | he
    · rw [he]
    · exact le_of_lt he.2.2

theorem outer_seats (hi : i ∉ s.Z) :
    Seats s.E ((univ \ s.Z).erase i) s.K := by
  obtain ⟨σ,hσ,hfix,hgain⟩ := s.outside_route hi
  let H := (univ \ s.Z).erase i
  let d (j : ↥H) := s.b (σ j)
  have hO (j : ↥H) : σ j ∉ s.Z ∧ σ j ≠ s.t := by
    obtain ⟨hji,hj'⟩ := mem_erase.mp j.2
    refine ⟨?_,fun e => hji (σ.injective (e.trans hσ.symm))⟩
    intro h
    have he := σ.injective (hfix _ h)
    exact (mem_sdiff.mp hj').2 (he ▸ h)
  have hK (j : ↥H) : d j ∈ s.K := by
    obtain ⟨ho,ht⟩ := hO j
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h' =>
      ho (s.data.ticket.inner ((s.data.ticket.active _ ht).1 h'))⟩,?_⟩
    intro h'
    obtain ⟨l,hl,hg⟩ := mem_biUnion.mp h'
    obtain ⟨g,hg',hgt⟩ := s.data.ticket.reject _ hl _ ho ht
    exact hgt.not_ge ((mem_eligible.mp hg).2 _ hg')
  refine ⟨d,?_,?_,?_⟩
  · intro j l he
    exact Subtype.ext (σ.injective (s.data.ticket.inj _ _ (hO j).2 (hO l).2 he))
  · intro j
    obtain ⟨hji,hj'⟩ := mem_erase.mp j.2
    have hgo := hgain j hji
    rw [s.data.ticket.old _ (hO j).1 (hO j).2] at hgo
    have hret : s.retain j ≤ s.v j (d j) := by
      rw [s.outside (mem_sdiff.mp hj').2]
      simpa only [value,sum_singleton,d] using hgo
    exact mem_raised.mpr ⟨mem_eligible.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (hK j)).1).2,
      fun g hg => (s.pays _ _ hg).trans hret⟩,hret⟩
  · ext g
    constructor
    · rintro hg
      obtain ⟨j,_,rfl⟩ := mem_image.mp hg
      exact hK j
    intro hg
    obtain ⟨hoo,hn⟩ := mem_sdiff.mp hg
    have hgc := (mem_sdiff.mp hoo).2
    obtain ⟨j,hjt,rfl⟩ := (s.data.ticket.image g).mp (fun h => hgc (mem_sdiff.mp h).1)
    have hj : j ∉ s.Z := fun hz => hn (mem_biUnion.mpr
      ⟨j,hz,mem_eligible.mpr ⟨hgc,s.data.ticket.paid _ hjt⟩⟩)
    have he : σ.symm j ∉ s.Z := by
      intro h
      have he := hfix _ h
      rw [σ.apply_symm_apply] at he
      exact hj (he.symm ▸ h)
    have hji : σ.symm j ≠ i := fun e => hjt ((σ.symm_apply_eq.mp e).trans hσ)
    let l : ↥H := ⟨σ.symm j,mem_erase.mpr ⟨hji,mem_sdiff.mpr ⟨mem_univ _,he⟩⟩⟩
    exact mem_image.mpr ⟨l,mem_attach _ _,congrArg s.b (σ.apply_symm_apply j)⟩

theorem AS : s.A ⊆ s.S := biUnion_subset_biUnion_of_subset_left _ s.XZ

theorem pure : s.S ⊆ univ \ s.C := by
  intro g hg
  obtain ⟨i,_,he⟩ := mem_biUnion.mp hg
  exact mem_sdiff.mpr ⟨mem_univ _,(mem_eligible.mp he).1⟩

theorem AB : s.A ∪ s.B = s.S := by
  ext g; simp only [B,mem_union,mem_sdiff]; have := s.AS; grind

theorem SK : s.S ∪ s.K = univ \ s.C := by
  ext g; simp only [K,mem_union,mem_sdiff]; have h := s.pure; grind

theorem sepAB : Disjoint s.A s.B := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)

theorem sepSK : Disjoint s.S s.K := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)

theorem seats (hq : q ∈ s.X) (hm : m ∈ s.M) (hi : i ∉ s.Z) :
    Seats s.E (univ \ {q,m,i}) (univ \ s.C) := by
  have hsep := Disjoint.mono (erase_subset q _) (erase_subset m _) s.zones.apart
  have a := join_seats (s.left hq) (s.right hm) hsep s.sepAB
  rw [s.AB] at a
  have hqm : s.X.erase q ∪ s.M.erase m = s.Z \ {q,m} := by
    have hx := disjoint_left.mp s.zones.apart hq
    have hy := disjoint_right.mp s.zones.apart hm
    rw [← s.zones.partition]
    ext j; simp; grind
  rw [hqm] at a
  have hdis : Disjoint (s.Z \ {q,m}) ((univ \ s.Z).erase i) := by
    apply disjoint_left.mpr
    exact fun _ hz ho => (mem_sdiff.mp (mem_of_mem_erase ho)).2 (mem_sdiff.mp hz).1
  have z := join_seats a (s.outer_seats hi) hdis s.sepSK
  have he : (s.Z \ {q,m}) ∪ (univ \ s.Z).erase i = univ \ {q,m,i} := by
    have := s.XZ hq
    have := s.MZ hm
    ext j; simp; grind
  rwa [he,s.SK] at z

/-- A rival paid 222 assignment need not keep any old threshold in Z.
Outside it suffices to retain old prices and change the pair at t. -/
theorem forbid {P : Finset I} {T V : I → Finset G}
    (a : Mounted s.v s.C s.retain P T V)
    (hp : ∀ i ∈ P, (V i).card = 2)
    (hne : s.t ∈ P → T s.t ≠ s.W s.t) : False := by
  apply s.prior.forbid s.data.toCrossing s.top s.data.first s.data.second a.paid hp
  · intro j hj _
    rw [← s.outside hj]; exact a.bound _
  · apply lt_of_le_of_ne
    · rw [← s.outside s.out]; exact a.bound _
    intro he
    have heq := (s.generic _ he).symm
    by_cases ht : s.t ∈ P
    · rw [a.active _ ht] at heq
      exact hne ht heq
    obtain ⟨g,_,hg⟩ := a.paid.bare _ ht
    rw [heq] at hg
    have h2 := s.pair
    rw [hg,card_singleton] at h2
    contradiction

theorem no_three {Q V J : Finset G} (hq : q ∈ s.X) (hm : m ∈ s.M)
    (hi : i ∉ s.Z) (hQ : FundedPair s.v s.C q Q)
    (hV : FundedPair s.v s.C m V) (hJ : J ⊆ s.C) (h2 : J.card = 2)
    (hgt : value s.v i (s.W i) < value s.v i J)
    (hQV : Disjoint Q V) (hQJ : Disjoint Q J) (hVJ : Disjoint V J) : False := by
  have hqm : q ≠ m := fun e => disjoint_left.mp s.zones.apart hq (e.symm ▸ hm)
  have hqi : q ≠ i := fun e => hi (e ▸ s.XZ hq)
  have hmi : m ≠ i := fun e => hi (e ▸ s.MZ hm)
  have hpair : FundedPair s.v s.C i J :=
    ⟨h2,hJ,fun g hg => (s.prior.paid.paid i g hg).trans hgt.le⟩
  obtain ⟨B,a,hp⟩ := three_mount s.nn hqm hqi hmi (s.seats hq hm hi)
    hQ hV hpair hQV hQJ hVJ
    (by rw [s.inside (s.XZ hq)]; exact hQ.pays _ (s.top.mem _))
    (by rw [s.inside (s.MZ hm)]; exact hV.pays _ (s.top.mem _))
    (by rw [s.outside hi]; exact hgt.le)
  apply s.forbid a hp
  intro ht
  have hqt : s.t ≠ q := fun e => s.out (e.symm ▸ s.XZ hq)
  have hmt : s.t ≠ m := fun e => s.out (e.symm ▸ s.MZ hm)
  have hti : s.t = i := by simpa [hqt,hmt] using ht
  subst i
  simp only [tri,ite_eq_right hqt,ite_eq_right hmt]
  intro he
  rw [he] at hgt; exact hgt.false

#print axioms outer_seats
#print axioms no_three
end Scene
end EFXNPlusFive.OneSide
