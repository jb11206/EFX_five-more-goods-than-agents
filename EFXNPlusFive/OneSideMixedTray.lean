import EFXNPlusFive.OneSideMixedPair
import EFXNPlusFive.OneSideLooseEnd

/-!
# A common loose-triple mount for the final mixed exits

In the second inner zone one can set any higher prices which the new
singletons and the one designated centre packet actually pay. This is
needed when the centre has been chosen at a Pareto maximum, not just
at the original floor.
-/
namespace EFXNPlusFive.OneSide.Scene
open Finset Matching PaidFour TwoTops Early Loose

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {s : Scene I G} {i q m : I} {r d z : G} {p : I → ℝ} {V : I → Finset G}

structure Patch (s : Scene I G) (m : I) (d : G) (p : I → ℝ) : Prop where
  holder : m ∈ s.M
  dom : ∀ i, s.retain i ≤ p i
  off : ∀ i ∉ s.M, p i = s.retain i
  assigned : p m ≤ value s.v m {s.k,d}
  localSeats : Seats (raised s.v s.C p) (s.M.erase m) s.B

theorem Patch.lift (a : Patch s m d p) {D : Finset I} {Q : Finset G}
    (hd : ∀ i ∈ D, i ∉ s.M) (hs : Seats s.E D Q) : Seats (raised s.v s.C p) D Q := by
  obtain ⟨f,hinj,he,him⟩ := hs
  refine ⟨f,hinj,fun i => ?_,him⟩
  rw [mem_raised,a.off _ (hd _ i.2)]
  exact mem_raised.mp (he i)

theorem Patch.seats (a : Patch s m d p) (hq : q ∈ s.X) :
    Seats (raised s.v s.C p) (univ \ {q,m,s.t}) (univ \ s.C) := by
  have hm := a.holder
  have hi := s.out
  have hsep := Disjoint.mono (erase_subset q _) (erase_subset m _) s.zones.apart
  have x := a.lift (fun _ hh => disjoint_left.mp s.zones.apart (mem_of_mem_erase hh)) (s.left hq)
  have o := a.lift (fun _ hh hh' => (mem_sdiff.mp (mem_of_mem_erase hh)).2 (s.MZ hh'))
    (s.outer_seats hi)
  have b := join_seats x a.localSeats hsep s.sepAB
  rw [s.AB] at b
  have hqm : s.X.erase q ∪ s.M.erase m = s.Z \ {q,m} := by
    have hx := disjoint_left.mp s.zones.apart hq
    have hy := disjoint_right.mp s.zones.apart hm
    rw [← s.zones.partition]
    ext j; simp; grind
  rw [hqm] at b
  have hdis : Disjoint (s.Z \ {q,m}) ((univ \ s.Z).erase s.t) := by
    apply disjoint_left.mpr
    exact fun _ hz ho => (mem_sdiff.mp (mem_of_mem_erase ho)).2 (mem_sdiff.mp hz).1
  have z := join_seats b o hdis s.sepSK
  have he : (s.Z \ {q,m}) ∪ (univ \ s.Z).erase s.t = univ \ {q,m,s.t} := by
    have := s.XZ hq
    have := s.MZ hm
    ext j; simp; grind
  rwa [he,s.SK] at z

structure Placed (s : Scene I G) (q m : I) (r d z : G) (p : I → ℝ)
    (V : I → Finset G) : Prop where
  paid : PaidThree s.v s.C {q,m,s.t} V
  bound : ∀ i, p i ≤ value s.v i (V i)
  first : V q = {s.h,r}
  second : V m = {s.k,d}
  last : V s.t = s.Y
  tray : Tray s.v s.C s.h s.k m V V z

theorem Patch.place (a : Patch s m d p) (hq : q ∈ s.X)
    (hr : r ∈ s.U) (hd : d ∈ s.U.erase r) (hz : z ∈ (s.U.erase r).erase d) :
    ∃ V, Placed s q m r d z p V := by
  have hqm : q ≠ m := fun e => disjoint_left.mp s.zones.apart hq (e.symm ▸ a.holder)
  have hqt : q ≠ s.t := fun e => s.out (e ▸ s.XZ hq)
  have hmt : m ≠ s.t := fun e => s.out (e ▸ s.MZ a.holder)
  obtain ⟨hdr,hdu⟩ := mem_erase.mp hd
  obtain ⟨hzd,hz'⟩ := mem_erase.mp hz
  obtain ⟨hzr,hzu⟩ := mem_erase.mp hz'
  have hrl := s.UL hr
  have hdl := s.UL hdu
  have hzl := s.UL hzu
  have hK := s.kne hdl
  have hH := s.hne hrl
  have hHK := s.zones.diff
  have hQ := s.hpair hq hrl
  have hM : FundedPair s.v s.C m {s.k,d} := ⟨card_pair hK,
    insert_subset s.kmem (singleton_subset_iff.mpr (s.LC hdl)),
    fun g hg => ((s.pays m g hg).trans (a.dom _)).trans a.assigned⟩
  have hT : p s.t ≤ value s.v s.t s.Y := by
    rw [a.off _ (fun h => s.out (s.MZ h)),s.outside s.out]; exact s.data.first.le
  have hQp : p q ≤ value s.v q {s.h,r} := by
    rw [a.off _ (disjoint_left.mp s.zones.apart hq),s.inside (s.XZ hq)]
    exact hQ.pays _ (s.top.mem _)
  have sep : Disjoint ({s.h,r} : Finset G) {s.k,d} := by
    simp [hHK.symm,(s.hne hdl).symm,s.kne hrl,hdr]
  have hY : s.h ∉ s.Y := fun hy => s.hlow (s.YL hy)
  have kY : s.k ∉ s.Y := fun hy => s.klow (s.YL hy)
  have sepQ : Disjoint ({s.h,r} : Finset G) s.Y :=
    disjoint_insert_left.mpr ⟨hY,disjoint_singleton_left.mpr (disjoint_right.mp s.data.apart hr)⟩
  have sepM : Disjoint ({s.k,d} : Finset G) s.Y :=
    disjoint_insert_left.mpr ⟨kY,disjoint_singleton_left.mpr (disjoint_right.mp s.data.apart hdu)⟩
  let T := tri q m {s.h,r} {s.k,d} s.Y
  have tq : T q = {s.h,r} := ite_eq_left rfl
  have tm : T m = {s.k,d} := by simp [T,tri,hqm.symm]
  have tt : T s.t = s.Y := by simp [T,tri,hqt.symm,hmt.symm]
  have hs : ∃ V, Mounted s.v s.C p {q,m,s.t} T V := by
    apply mount s.nn (card_eq_three.mpr ⟨q,m,s.t,hqm,hqt,hmt,rfl⟩) (a.seats hq) T
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | hi
      · rw [tq]; exact ⟨hQ.two.ge,hQ.inside,hQ.pays,hQp⟩
      · rw [tm]; exact ⟨hM.two.ge,hM.inside,hM.pays,a.assigned⟩
      · rw [hi,tt,s.data.left.1]
        exact ⟨by decide,s.data.left.2,fun g hg =>
          ((s.pays _ _ hg).trans (a.dom _)).trans hT,hT⟩
    · intro i hi j hj hne
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;> subst i j
      all_goals first | exact (hne rfl).elim | rw [tq,tm]; exact sep |
        rw [tq,tt]; exact sepQ | rw [tm,tq]; exact sep.symm |
        rw [tm,tt]; exact sepM | rw [tt,tq]; exact sepQ.symm |
        rw [tt,tm]; exact sepM.symm
    · intro i j hj D hp hb
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with hj | hj | hj
      · rw [hj,tq]; exact covers_of_atoms s.nn hQ.two.le (fun g hg => hp _ (hQ.inside hg))
      · rw [hj,tm]; exact covers_of_atoms s.nn hM.two.le (fun g hg => hp _ (hM.inside hg))
      · rw [hj,tt]
        exact fun g hg => (((s.Yguard i).2 _ hg).trans (a.dom _)).trans hb
  obtain ⟨V,b⟩ := hs
  have eqQ : V q = {s.h,r} := (b.active _ (by simp)).trans tq
  have eqM : V m = {s.k,d} := (b.active _ (by simp)).trans tm
  have eqT : V s.t = s.Y := (b.active _ (by simp)).trans tt
  have hc : z ∈ s.C := s.LC hzl
  have h3 (i) (hi : (V i).card = 3) : i = s.t := by
    by_cases hp : i ∈ ({q,m,s.t} : Finset I)
    · simp only [mem_insert,mem_singleton] at hp
      rcases hp with hh | hh | hh
      · rw [hh,eqQ,hQ.two] at hi; contradiction
      · rw [hh,eqM,hM.two] at hi; contradiction
      · exact hh
    obtain ⟨g,_,e⟩ := b.paid.bare _ hp
    rw [e,card_singleton] at hi; contradiction
  refine ⟨V,b.paid,b.bound,eqQ,eqM,eqT,?_,?_,?_,b.paid.unique,?_,
    fun i j hi hj => (h3 _ hi).trans (h3 _ hj).symm,fun _ _ => le_rfl,
    ⟨m,value_mono_of_nonnegative _ s.nn _ (subset_insert _ _)⟩⟩
  · rw [← s.zones.all]; exact hzl
  · intro i hi
    by_cases hp : i ∈ ({q,m,s.t} : Finset I)
    · simp only [mem_insert,mem_singleton] at hp
      rcases hp with hh | hh | hh
      · simp [hh,eqQ,(s.hne hzl).symm,hzr] at hi
      · simp [hh,eqM,(s.kne hzl).symm,hzd] at hi
      · rw [hh,eqT] at hi; exact disjoint_left.mp s.data.apart hi hzu
    obtain ⟨g,hg,e⟩ := b.paid.bare _ hp
    rw [e,mem_singleton] at hi
    exact hg (hi ▸ hc)
  · intro g hg
    by_cases hgc : g ∈ s.C
    · by_cases hgm : g ∈ univ.image s.f
      · rw [s.zones.all,mem_insert,mem_singleton] at hgm
        rcases hgm with hh | hh
        · exact ⟨q,by simp [eqQ,hh]⟩
        · exact ⟨m,by simp [eqM,hh]⟩
      have hlow : g ∈ s.C \ univ.image s.f := mem_sdiff.mpr ⟨hgc,hgm⟩
      rw [← s.data.partition,mem_union] at hlow
      rcases hlow with hy | hu
      · exact ⟨s.t,eqT.symm ▸ hy⟩
      have eU : s.U = {r,d,z} := by
        symm
        apply eq_of_subset_of_card_le (insert_subset hr (insert_subset hdu
          (singleton_subset_iff.mpr hzu)))
        rw [s.data.right.1,card_eq_three.mpr ⟨r,d,z,hdr.symm,hzr.symm,hzd.symm,rfl⟩]
      rw [eU,mem_insert,mem_insert,mem_singleton] at hu
      rcases hu with hu | hu | hu
      · exact ⟨q,by simp [eqQ,hu]⟩
      · exact ⟨m,by simp [eqM,hu]⟩
      · exact (hg hu).elim
    exact b.paid.outside g hgc
  · intro i
    by_cases hp : i ∈ ({q,m,s.t} : Finset I)
    · simp only [mem_insert,mem_singleton] at hp
      rcases hp with hh | hh | hh
      · rw [hh,eqQ]; exact Or.inr (Or.inl ⟨hQ.inside,hQ.two,Or.inl
          ⟨mem_insert_self _ _,by simp [hHK.symm,s.kne hrl]⟩⟩)
      · rw [hh,eqM]; exact Or.inr (Or.inl ⟨hM.inside,hM.two,Or.inr
          ⟨mem_insert_self _ _,by simp [hHK,s.hne hdl]⟩⟩)
      · rw [hh,eqT]; exact Or.inr (Or.inr ⟨by rw [← s.zones.all]; exact s.YL,s.data.left.1⟩)
    exact Or.inl (b.paid.bare _ hp)

theorem pad {r d : G} (hr : r ∈ s.U) (hd : d ∈ s.U.erase r) :
    ∃ z ∈ (s.U.erase r).erase d, True := by
  have hh : 0 < ((s.U.erase r).erase d).card := by
    rw [card_erase_of_mem hd,card_erase_of_mem hr,s.data.right.1]; decide
  obtain ⟨z,hz⟩ := card_pos.mp hh
  exact ⟨z,hz,trivial⟩

/-- If there is no such witness, a direct loose-triple seed suffices.
There is no assumption about where the old paired holders now sit. -/
theorem witness (s : Scene I G) :
    ∃ m ∈ s.M, ∃ P ⊆ s.L, FundedPair s.v s.C m P := by
  obtain ⟨q,hq⟩ := s.zones.nonempty
  obtain ⟨m,hm,hk⟩ := s.kRow
  obtain ⟨r,d,z,hrd,hrz,hdz,he⟩ := card_eq_three.mp s.data.right.1
  have hr : r ∈ s.U := by simp [he]
  have hd : d ∈ s.U.erase r := by simp [he,hrd.symm]
  have hz : z ∈ (s.U.erase r).erase d := by simp [he,hrz.symm,hdz.symm]
  have hD := s.kpair hk (s.UL (mem_of_mem_erase hd))
  have hpatch : Patch s m d s.retain := ⟨hm,fun _ => le_rfl,fun _ _ => rfl,
    by rw [s.inside (s.MZ hm)]; exact hD.pays _ (s.top.mem _),s.right hm⟩
  obtain ⟨V,b⟩ := hpatch.place hq hr hd hz
  by_contra hn
  have hlow (i : I) (P) (hP : P ⊆ s.C \ {s.h,s.k}) (h2 : P.card = 2) :
      value s.v i P ≤ s.retain i := by
    rw [← s.zones.all] at hP
    by_cases hi : i ∈ s.Z
    · by_contra! h
      have hp : FundedPair s.v s.C i P :=
        ⟨h2,hP.trans s.LC,fun _ hg => (s.pays _ _ hg).trans h.le⟩
      rw [← s.zones.partition,mem_union] at hi
      exact hi.elim (fun hx => s.no_X_pair hx hP hp) (fun hy => hn ⟨i,hy,P,hP,hp⟩)
    rw [s.outside hi]; exact s.data.pairs _ hi _ hP h2
  have seed : Seed s.v s.C s.h s.k m {q,m,s.t} V := by
    refine ⟨s.nn,b.paid,fun i P hP h2 => (hlow i P hP h2).trans (b.bound _),
      ⟨z,b.tray⟩,⟨s.hmem,s.kmem,s.zones.diff⟩,?_,?_,?_⟩
    · intro P hP h2
      have h := hlow m P hP h2
      rwa [s.inside (s.MZ hm),hk] at h
    · rw [← hk]; exact s.top.price m
    · intro i hi hi'
      have ht : s.f i = s.h := by
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with hh | hh | hh
        · rw [hh]; exact s.zones.first q hq
        · contradiction
        · rw [hh]; exact s.zones.last _ s.out
      rw [← ht]; exact s.top.price i
  exact s.no seed.complete

theorem Placed.no_bare (b : Placed s q m r d z p V) {g : G}
    (hg : g ∉ s.C) (guard : ∀ i, s.v i g ≤ p i) : False := by
  obtain ⟨j,hj⟩ := b.paid.outside _ hg
  have hjq : j ∉ ({q,m,s.t} : Finset I) := fun h => hg ((b.paid.active _ h).2 hj)
  obtain ⟨u,_,hu⟩ := b.paid.bare j hjq
  rw [hu,mem_singleton] at hj
  subst u
  exact s.no (complete_bare_source s.nn b.paid.efx b.paid.unique b.tray.free b.tray.cover
    (fun i => b.paid.paid _ _ (mem_sdiff.mp b.tray.spare).1) hu (fun i => by
      simpa [hu,value] using (guard i).trans (b.bound _)))

theorem Placed.no_guard (b : Placed s q m r d z p V)
    (guard : ∀ i, Covers s.v i (V i) (insert z (V m))) : False := by
  apply s.no
  apply b.tray.realise
  refine ⟨fun j => j.1,fun _ _ he => Subtype.ext he,?_⟩
  intro i
  apply mem_fits.mpr
  intro j g hg
  apply le_trans _ (value_mono_of_nonnegative s.v s.nn i.1 (full_sub (B := V) (t := m) (z := z) _))
  by_cases hj : j = m
  · rw [hj,full_on] at hg ⊢; exact guard i g hg
  rw [full_off hj] at hg ⊢
  exact b.paid.efx _ _ _ hg

#print axioms Patch.place
#print axioms witness
#print axioms Placed.no_guard
end EFXNPlusFive.OneSide.Scene
