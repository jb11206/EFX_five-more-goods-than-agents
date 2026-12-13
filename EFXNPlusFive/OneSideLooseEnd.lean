import EFXNPlusFive.OneSideLoose

/-!
# A single-vacancy proof of the guarded loose-triple exit

Use all actual heads of the final packets as the matching test.
In a failed Hall set the k-bearing slot is never reached. Either at
most one non-pure packet is reached (giving a pure-source completion)
or both the h packet and the low triple are reached. In the latter case
every unreached original holder, apart from the vacancy, was bare.
Those bare labels must still be there, leaving no room for k.
-/
namespace EFXNPlusFive.OneSide.Loose
open Finset Matching Early

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C D X Y : Finset G} {h k z : G}
    {P S R : Finset I} {W B : I → Finset G} {t a : I}

noncomputable def fits (v : I → G → ℝ) (B : I → Finset G) (j : I) : Finset I := by
  classical
  exact univ.filter fun i => ∀ b, Covers v i (B j) (B b)

omit [Fintype G] [DecidableEq I] in
theorem mem_fits {i j : I} :
    i ∈ fits v B j ↔ ∀ b, Covers v i (B j) (B b) := by
  classical
  simp [fits]

def full (B : I → Finset G) (t : I) (z : G) : I → Finset G :=
  change B t (insert z (B t))

omit [Fintype I] [Fintype G] in
theorem full_on : full B t z t = insert z (B t) := change_on

omit [Fintype I] [Fintype G] in
theorem full_off (ha : a ≠ t) : full B t z a = B a := change_off ha

omit [Fintype I] [Fintype G] in
theorem full_sub (i) : B i ⊆ full B t z i := by
  by_cases hi : i = t
  · rw [hi,full_on]; exact subset_insert _ _
  · rw [full_off hi]

namespace Tray
variable (u : Tray v C h k t W B z)
include u

theorem realise (hm : MatchOn (fits v (full B t z)) univ) : ∃ a, IsEFX v a := by
  obtain ⟨p,hp,he⟩ := hm
  let d (j : I) := p ⟨j,mem_univ _⟩
  have hd : Function.Injective d := fun _ _ e => congrArg Subtype.val (hp e)
  let σ : Equiv.Perm I := Equiv.ofBijective d ⟨hd,Finite.injective_iff_surjective.mp hd⟩
  let X (i) := full B t z (σ.symm i)
  apply exists_efx_of_bundles v X
  · intro g
    have : ∃ j, g ∈ full B t z j := by
      by_cases hg : g = z
      · exact ⟨t,by rw [full_on,hg]; exact mem_insert_self _ _⟩
      obtain ⟨j,hj⟩ := u.cover g hg
      exact ⟨j,full_sub j hj⟩
    obtain ⟨j,hj⟩ := this
    exact ⟨σ j,by simpa [X] using hj⟩
  · exact fun i j g hi hj => σ.symm.injective (u.change_unique (Subset.refl _) _ _ g hi hj)
  · intro i j
    have hs : σ (σ.symm i) ∈ fits v (full B t z) (σ.symm i) := he ⟨σ.symm i,mem_univ _⟩
    rw [Equiv.apply_symm_apply] at hs
    exact mem_fits.mp hs (σ.symm j)

omit [Fintype G] in
theorem excess (w : Seed v C h k t P W) (opt : Best v C h k t W B)
    (hbad : (S.biUnion (fits v (full B t z))).card < S.card) :
    t ∈ S ∧ S.biUnion (fits v (full B t z)) = S.erase t := by
  have hs : S.erase t ⊆ S.biUnion (fits v (full B t z)) := by
    intro i hi
    obtain ⟨hit,his⟩ := mem_erase.mp hi
    refine mem_biUnion.mpr ⟨i,his,mem_fits.mpr ?_⟩
    intro b
    rw [full_off hit]
    by_cases hb : b = t
    · rw [hb,full_on]; exact u.guard w opt hit
    · rw [full_off hb]
      exact fun g hg => ((u.shape b).at_old w i g hg).trans (u.keep i hit)
  have ht : t ∈ S := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at hs
    exact hbad.not_ge (card_le_card hs)
  exact ⟨ht,(eq_of_subset_of_card_le hs (by rw [card_erase_of_mem ht]; omega)).symm⟩

omit u [Fintype G] in
/-- Every other deletion is paid. If a head of the enlarged slot is
too dear, the enlarged slot itself pays all heads. -/
theorem enter (w : Seed v C h k t P W) (ht : t ∈ S)
    (he : S.biUnion (fits v (full B t z)) = R)
    {i j : I} (hj : j ∈ S) (hp : ∀ b, b ≠ t → Covers v i (full B t z j) (B b)) :
    i ∈ R := by
  rw [← he]
  by_cases hc : Covers v i (full B t z j) (full B t z t)
  · refine mem_biUnion.mpr ⟨j,hj,mem_fits.mpr ?_⟩
    intro b
    by_cases hb : b = t
    · rw [hb]; exact hc
    · rw [full_off hb]; exact hp b hb
  have hle : value v i (full B t z j) ≤ value v i (full B t z t) :=
    le_of_not_ge (fun h => hc (covers_of_whole w.nn h))
  refine mem_biUnion.mpr ⟨t,ht,mem_fits.mpr ?_⟩
  intro b
  by_cases hb : b = t
  · rw [hb]; exact covers_of_whole w.nn le_rfl
  · rw [full_off hb]; exact fun g hg => (hp b hb g hg).trans hle

omit [Fintype G] in
theorem enter_old (w : Seed v C h k t P W) (ht : t ∈ S)
    (he : S.biUnion (fits v (full B t z)) = R)
    {i j : I} (hj : j ∈ S) (hp : value v i (W i) ≤ value v i (full B t z j)) :
    i ∈ R := by
  apply enter w ht he hj
  exact fun b _ g hg => ((u.shape b).at_old w i g hg).trans hp

omit [Fintype G] in
theorem no_k (w : Seed v C h k t P W) (ht : t ∈ S)
    (he : S.biUnion (fits v (full B t z)) = S.erase t)
    {j : I} (hj : j ∈ S) : k ∉ B j := by
  intro hk
  have hp : v t k ≤ value v t (full B t z j) :=
    atom_below_whole w.nn le_rfl (full_sub j hk)
  exact notMem_erase _ _ (enter w ht he hj (fun b _ => (u.shape b).at_hole w hp))

end Tray

namespace Tray
variable (u : Tray v C h k t W B z)
include u

/-- If the reached slots include at most one non-pure body, their
original pure owners exhaust the reached rows. A weakly improving
permutation of just these old pure positions gives a global source. -/
theorem two_active (w : Seed v C h k t P W) (no : ¬ ∃ a, IsEFX v a)
    (ht : t ∈ S) (he : S.biUnion (fits v (full B t z)) = S.erase t) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ Bare C (B i) ∧ ¬ Bare C (B j) := by
  classical
  by_contra hn
  let R := S.erase t
  have hne : R.Nonempty := by
    obtain ⟨i,hi⟩ := u.witness
    exact ⟨i,u.enter_old w ht he ht (by rw [full_on]; exact hi)⟩
  let L := S.filter (fun j => Bare C (B j))
  have hnb (j) (hj : j ∈ S \ L) : ¬ Bare C (B j) :=
    fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
  have hone : (S \ L).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hh
    exact hn ⟨i,(mem_sdiff.mp hi).1,j,(mem_sdiff.mp hj).1,hh,hnb _ hi,hnb _ hj⟩
  have hown (j : ↥L) : ∃ m, m ∉ P ∧ W m = B j := by
    obtain ⟨x,hx,he⟩ := (mem_filter.mp j.2).2
    obtain ⟨m,hxm⟩ := w.paid.outside x hx
    have hm : m ∉ P := fun h => hx ((w.paid.active m h).2 hxm)
    obtain ⟨y,_,hy⟩ := w.paid.bare m hm
    rw [hy,mem_singleton] at hxm
    exact ⟨m,hm,by rw [he,hy,hxm]⟩
  choose own hown using hown
  have inj : Function.Injective own := by
    intro i j e
    have hij : B i = B j := (hown i).2.symm.trans ((congrArg W e).trans (hown j).2)
    obtain ⟨x,hx⟩ := (u.shape i).ne
    exact Subtype.ext (u.unique _ _ x hx (hij ▸ hx))
  have hor (j : ↥L) (i) (hi : value v i (W i) ≤ value v i (W (own j))) : i ∈ R := by
    apply u.enter_old w ht he (mem_filter.mp j.2).1
    rw [(hown j).2] at hi
    exact hi.trans (value_mono_of_nonnegative v w.nn i (full_sub _))
  have him : L.attach.image own = R := by
    apply eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨j,_,rfl⟩ := mem_image.mp hm
      exact hor j _ le_rfl
    · unfold R
      rw [card_image_of_injective L.attach inj,card_attach,card_erase_of_mem ht]
      have hsum := card_sdiff_add_card_eq_card (show L ⊆ S from filter_subset _ _)
      omega
  have hbare (m) (hm : m ∈ R) : m ∉ P := by
    rw [← him] at hm
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    exact (hown j).1
  have hg (i) (hi : i ∉ R) (m) (hm : m ∈ R) : value v i (W m) ≤ value v i (W i) := by
    rw [← him] at hm
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    exact le_of_not_ge (fun h => hi (hor j i h))
  obtain ⟨σ,r,hr,hp,hsrc⟩ := w.paid.reseat_exterior R hne hbare hg
  obtain ⟨x,hx⟩ := w.start
  apply no
  apply hp.bare_exit_of_one_spare w.nn (mem_sdiff.mp hx.spare).1 (fun i => hx.free (σ i)) _ hr hsrc
  intro g hne'
  obtain ⟨i,hi⟩ := hx.cover g hne'
  exact ⟨σ.symm i,by simpa using hi⟩

omit [Fintype G] in
/-- The k-bearing slot cannot lie outside the reached slots if every
old unvisited holder was bare. The injection here concerns physical
goods, independent of their current prices or owners. -/
theorem count_k (w : Seed v C h k t P W) (ht : t ∈ S)
    (he : S.biUnion (fits v (full B t z)) = S.erase t) (hp : P ⊆ S) : False := by
  classical
  let D := univ \ S
  have hkn : k ≠ z := by
    intro e
    exact (mem_sdiff.mp u.spare).2 (e ▸ (show k ∈ ({h,k} : Finset G) by simp))
  obtain ⟨r,hr⟩ := u.cover k hkn
  have hrd : r ∈ D := mem_sdiff.mpr ⟨mem_univ _,fun h => u.no_k w ht he h hr⟩
  have slot (i : ↥D) : ∃ j ∈ D.erase r, W i ⊆ B j := by
    have his := (mem_sdiff.mp i.2).2
    obtain ⟨x,hx,hix⟩ := w.paid.bare i (fun hi => his (hp hi))
    obtain ⟨j,hj⟩ := u.cover x (fun e => hx (e.symm ▸ (mem_sdiff.mp u.spare).1))
    have hs : W i ⊆ B j := by rw [hix]; exact singleton_subset_iff.mpr hj
    have hjd : j ∈ D := by
      refine mem_sdiff.mpr ⟨mem_univ _,fun h => his (mem_erase.mp (u.enter_old w ht he h ?_)).2⟩
      exact value_mono_of_nonnegative v w.nn i (hs.trans (full_sub j))
    have hjr : j ≠ r := by
      intro e
      have hkr : k ∈ B j := e.symm ▸ hr
      rcases u.shape j with ⟨g,hg,hb⟩ | ⟨hc,_⟩ | ⟨hc,_⟩
      · rw [hb,mem_singleton] at hkr
        exact hg (hkr ▸ w.centre.2.1)
      · exact hx (hc hj)
      · exact hx (mem_sdiff.mp (hc hj)).1
    exact ⟨j,mem_erase.mpr ⟨hjr,hjd⟩,hs⟩
  choose σ hσ using slot
  have inj : Function.Injective σ := by
    intro i j e
    obtain ⟨x,hx,hix⟩ := w.paid.bare i (fun hi => (mem_sdiff.mp i.2).2 (hp hi))
    obtain ⟨y,hy,hjy⟩ := w.paid.bare j (fun hj => (mem_sdiff.mp j.2).2 (hp hj))
    have hm : x ∈ W i := by rw [hix]; exact mem_singleton_self _
    have hn : y ∈ W j := by rw [hjy]; exact mem_singleton_self _
    have hx' := (hσ i).2 hm
    rw [e] at hx'
    have hy' := (hσ j).2 hn
    have hxy : x = y := by
      rcases u.shape (σ j) with ⟨g,_,hb⟩ | ⟨hc,_⟩ | ⟨hc,_⟩
      · rw [hb,mem_singleton] at hx' hy'
        exact hx'.trans hy'.symm
      · exact (hx (hc hx')).elim
      · exact (hy (mem_sdiff.mp (hc hy')).1).elim
    exact Subtype.ext (w.paid.unique _ _ x hm (hxy.symm ▸ hn))
  have hsub : D.attach.image σ ⊆ D.erase r := image_subset_iff.mpr fun i _ => (hσ i).1
  have hc := card_le_card hsub
  rw [card_image_of_injective _ inj,card_attach] at hc
  exact (card_erase_lt_of_mem hrd).not_ge hc

/-- In a failure both the h body and the unique low triple are
reached. For an old major holder, the better of those two bodies pays
the active atoms and every low-triple head simultaneously. -/
theorem no_excess (w : Seed v C h k t P W) (opt : Best v C h k t W B)
    (no : ¬∃ a, IsEFX v a) (hbad : (S.biUnion (fits v (full B t z))).card < S.card) :
    False := by
  obtain ⟨ht,he⟩ := u.excess w opt hbad
  obtain ⟨i,hi,j,hj,hij,hni,hnj⟩ := u.two_active w no ht he
  have kind (q) (hq : q ∈ S) (hn : ¬Bare C (B q)) : h ∈ B q ∨ (B q).card = 3 := by
    rcases (u.shape q).resolve_left hn with ⟨_,_,hm⟩ | ⟨_,hc⟩
    · exact Or.inl (hm.resolve_right (fun hh => u.no_k w ht he hq hh.1)).1
    · exact Or.inr hc
  have both : ∃ a ∈ S, h ∈ B a ∧ ∃ b ∈ S, (B b).card = 3 := by
    rcases kind i hi hni with hh | h3 <;> rcases kind j hj hnj with hh' | h3'
    · exact (hij (u.unique _ _ _ hh hh')).elim
    · exact ⟨i,hi,hh,j,hj,h3'⟩
    · exact ⟨j,hj,hh',i,hi,h3⟩
    · exact (hij (u.one i j h3 h3')).elim
  obtain ⟨p,hp,hh,q,hq,h3⟩ := both
  apply u.count_k w ht he
  intro i hi
  by_cases hit : i = t
  · rwa [hit]
  have best : ∃ j ∈ S, value v i (B p) ≤ value v i (full B t z j) ∧
      value v i (B q) ≤ value v i (full B t z j) := by
    have hle (j) : value v i (B j) ≤ value v i (full B t z j) :=
      value_mono_of_nonnegative v w.nn i (full_sub j)
    rcases le_total (value v i (B p)) (value v i (B q)) with h | h
    · exact ⟨q,hq,h.trans (hle q),hle q⟩
    · exact ⟨p,hp,hle p,h.trans (hle p)⟩
  obtain ⟨b,hb,hbp,hbq⟩ := best
  apply (erase_subset t S)
  apply enter w ht he hb
  intro a _
  rcases u.shape a with ⟨x,_,rfl'⟩ | ⟨hs,hc,_⟩ | ⟨_,hc⟩
  · rw [rfl']; exact covers_of_bare w.nn i _ (card_singleton _)
  · exact covers_of_atoms w.nn hc.le (fun g hg =>
      (w.major i hi hit g (hs hg)).trans (atom_below_whole w.nn hbp hh))
  · rw [u.one a q hc h3]; exact covers_of_whole w.nn hbq

end Tray

/-- The guarded loose-triple application with no genericity assumption.
It needs no disjoint pure witnesses beyond the original assignment. -/
theorem Seed.complete (w : Seed v C h k t P W) : ∃ a, IsEFX v a := by
  obtain ⟨B,z,u,opt⟩ := w.best
  by_contra no
  rcases matchOn_or_violation (fits v (full B t z)) univ with hm | ⟨_,_,hb⟩
  · exact no (u.realise hm)
  · exact u.no_excess w opt no hb

#print axioms Tray.two_active
#print axioms Tray.count_k
#print axioms Seed.complete
end EFXNPlusFive.OneSide.Loose
