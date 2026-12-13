import EFXNPlusFive.OneSideMixedTray

/-!
# An actual transfer of a second-zone singleton to the exterior

The retained exterior matching excludes exactly its claimant. The
claimant takes the transferred label, with both inner pairs placed on
the second zone. This is a real capped-222 comparison; the original
exceptional pair at t disappears even when the claimant is not t.
-/
namespace EFXNPlusFive.OneSide.Scene
open Finset Matching PaidFour TwoTops Early

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    (s : Scene I G) {i q m n : I} {g d : G} {P : Finset G}

theorem Bpure (hg : g ∈ s.B) : g ∉ s.C :=
  (mem_sdiff.mp (s.pure (mem_sdiff.mp hg).1)).2

theorem X_guard (hg : g ∈ s.B) (hq : q ∈ s.X) : s.v q g ≤ s.retain q := by
  by_contra! h
  exact (mem_sdiff.mp hg).2 (mem_biUnion.mpr ⟨q,hq,mem_eligible.mpr ⟨s.Bpure hg,
    fun _ ha => (s.pays _ _ ha).trans h.le⟩⟩)

theorem exported (hg : g ∈ s.B) (hi : i ∉ s.Z) (h : s.retain i < s.v i g) :
    Seats s.E (univ \ s.Z) (insert g s.K) := by
  have hx : g ∈ s.E i :=
    mem_raised.mpr ⟨mem_eligible.mpr ⟨s.Bpure hg,
      fun _ ha => (s.pays _ _ ha).trans h.le⟩,h.le⟩
  have hs : Seats s.E {i} {g} := by
    refine ⟨fun _ => g,fun j l _ => Subtype.ext ?_,?_,?_⟩
    · exact (mem_singleton.mp j.2).trans (mem_singleton.mp l.2).symm
    · intro j; rw [mem_singleton.mp j.2]; exact hx
    · ext x
      constructor
      · intro h'
        obtain ⟨j,_,rfl⟩ := mem_image.mp h'
        exact mem_singleton_self _
      · intro h'
        exact mem_image.mpr ⟨⟨i,mem_singleton_self _⟩,mem_attach _ _,(mem_singleton.mp h').symm⟩
  have hn : g ∉ s.K := disjoint_left.mp s.sepSK (mem_sdiff.mp hg).1
  have z := join_seats hs (s.outer_seats hi)
    (disjoint_singleton_left.mpr (notMem_erase _ _)) (disjoint_singleton_left.mpr hn)
  rwa [singleton_union,insert_erase (mem_sdiff.mpr ⟨mem_univ _,hi⟩),singleton_union] at z

theorem shunt (hg : g ∈ s.B) (hq : q ∈ s.X) (hm : m ∈ s.M) (hn : n ∈ s.M)
    (ha : Seats s.E (s.M \ {m,n}) (s.B.erase g))
    (ho : Seats s.E (univ \ s.Z) (insert g s.K)) :
    Seats s.E (univ \ {q,m,n}) (univ \ s.C) := by
  have hsep := Disjoint.mono (erase_subset q _) (show s.M \ {m,n} ⊆ s.M from sdiff_subset)
    s.zones.apart
  have ab := join_seats (s.left hq) ha hsep
    (Disjoint.mono_right (erase_subset _ _) s.sepAB)
  have hqm : s.X.erase q ∪ (s.M \ {m,n}) = s.Z \ {q,m,n} := by
    have hx := disjoint_left.mp s.zones.apart hq
    have hy := disjoint_right.mp s.zones.apart hm
    have hz := disjoint_right.mp s.zones.apart hn
    rw [← s.zones.partition]
    ext j; simp; grind
  have hbe : s.A ∪ s.B.erase g = s.S.erase g := by
    have hx := disjoint_right.mp s.sepAB hg
    rw [← s.AB]
    ext j; simp; grind
  rw [hqm,hbe] at ab
  have hd' : Disjoint (s.Z \ {q,m,n}) (univ \ s.Z) :=
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1)
  have hsep' : Disjoint (s.S.erase g) (insert g s.K) := disjoint_insert_right.mpr
    ⟨notMem_erase _ _,Disjoint.mono_left (erase_subset _ _) s.sepSK⟩
  have z := join_seats ab ho hd' hsep'
  have he : (s.Z \ {q,m,n}) ∪ (univ \ s.Z) = univ \ {q,m,n} := by
    have := s.XZ hq
    have := s.MZ hm
    have := s.MZ hn
    ext j; simp; grind
  have hef : s.S.erase g ∪ insert g s.K = univ \ s.C := by
    have hx : g ∈ s.S := (mem_sdiff.mp hg).1
    rw [← s.SK]; ext j; simp; grind
  rwa [he,hef] at z

theorem safe (hg : g ∈ s.B) (hm : m ∈ s.M) (hn : n ∈ s.M) (hmn : m ≠ n)
    (ha : Seats s.E (s.M \ {m,n}) (s.B.erase g))
    (hp : FundedPair s.v s.C m P) (hl : P ⊆ s.L)
    (hd : d ∈ s.U) (hdp : d ∉ P) (hD : FundedPair s.v s.C n {s.k,d})
    (i : I) (hi : i ∉ s.M) : s.v i g ≤ s.retain i := by
  by_cases hz : i ∈ s.Z
  · rw [← s.zones.partition,mem_union] at hz
    exact s.X_guard hg (hz.resolve_right hi)
  by_contra! hgt
  obtain ⟨q,hq⟩ := s.zones.nonempty
  have hqm : q ≠ m := fun e => disjoint_left.mp s.zones.apart hq (e.symm ▸ hm)
  have hqn : q ≠ n := fun e => disjoint_left.mp s.zones.apart hq (e.symm ▸ hn)
  have hs := s.shunt hg hq hm hn ha (s.exported hg hz hgt)
  obtain ⟨r,hr,hrp,hrd⟩ := s.spare hp.two (s.UL hd)
  have hQ := s.hpair hq hr
  have hQP : Disjoint ({s.h,r} : Finset G) P :=
    disjoint_insert_left.mpr ⟨fun hh => s.hlow (hl hh),disjoint_singleton_left.mpr hrp⟩
  have hPD : Disjoint P ({s.k,d} : Finset G) :=
    disjoint_insert_right.mpr ⟨fun hh => s.klow (hl hh),disjoint_singleton_right.mpr hdp⟩
  have hQD : Disjoint ({s.h,r} : Finset G) {s.k,d} := by
    simp [s.zones.diff.symm,(s.hne (s.UL hd)).symm,s.kne hr,hrd.symm]
  obtain ⟨V,b,hp'⟩ := three_mount s.nn hqm hqn hmn hs hQ hp hD hQP hQD hPD
    (by rw [s.inside (s.XZ hq)]; exact hQ.pays _ (s.top.mem _))
    (by rw [s.inside (s.MZ hm)]; exact hp.pays _ (s.top.mem _))
    (by rw [s.inside (s.MZ hn)]; exact hD.pays _ (s.top.mem _))
  apply s.forbid b hp'
  intro ht
  have hsub : ({q,m,n} : Finset I) ⊆ s.Z :=
    insert_subset (s.XZ hq) (insert_subset (s.MZ hm) (singleton_subset_iff.mpr (s.MZ hn)))
  exact (s.out (hsub ht)).elim

#print axioms safe
end EFXNPlusFive.OneSide.Scene
