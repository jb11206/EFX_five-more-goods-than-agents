import EFXNPlusFive.OneSideMove

/-!
# Hall closure for a one-sided stock

Only the loose body is enlarged. A failure of matching from packet
indices to rows has one more slot than reachable rows. This forces a
closed nonempty set of original singleton holders, contrary to the
original selector. In particular this argument does not change its
priority order, and does not require an invariant ordering of the bare
seats after the inside moves.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour Early

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {A S R : Finset I} {h k z : G}
    {f : I → G} {rank : I → ℕ} {B P : I → Finset G} {r a : I} {X : Finset G}

/-- A slot pays all active atoms and every deletion of the enlarged
slot. Non-enlarged bodies have no further tests. -/
noncomputable def buyers (v : I → G → ℝ) (C : Finset G) (P : I → Finset G)
    (r : I) (X : Finset G) (j : I) : Finset I := by
  classical
  exact univ.filter fun i =>
    (∀ g ∈ C, v i g ≤ value v i (change P r X j)) ∧ Covers v i (change P r X j) X

theorem mem_buyers {i j : I} {C : Finset G} :
    i ∈ buyers v C P r X j ↔
      (∀ g ∈ C, v i g ≤ value v i (change P r X j)) ∧ Covers v i (change P r X j) X := by
  classical
  simp [buyers]

namespace Stock
variable (u : Stock v B A h k r P z)
include u

/-- Reverse a full slot matching to a literal owner-map allocation. -/
theorem realise (s : Setting v B rank A f h k r)
    (hm : MatchOn (buyers v (core B) P r (insert z (P r))) univ) :
    ∃ a, IsEFX v a := by
  obtain ⟨p,hp,he⟩ := hm
  let d (j : I) := p ⟨j,mem_univ _⟩
  have hd : Function.Injective d := fun _ _ e => congrArg Subtype.val (hp e)
  let σ : Equiv.Perm I := Equiv.ofBijective d ⟨hd,Finite.injective_iff_surjective.mp hd⟩
  let Q := change P r (insert z (P r))
  let W (i) := Q (σ.symm i)
  have hW (i) : (∀ g ∈ core B, v i g ≤ value v i (W i)) ∧
      Covers v i (W i) (insert z (P r)) := by
    have hs : σ (σ.symm i) ∈ buyers v (core B) P r (insert z (P r)) (σ.symm i) :=
      he ⟨σ.symm i,mem_univ _⟩
    rw [Equiv.apply_symm_apply] at hs
    exact mem_buyers.mp hs
  apply exists_efx_of_bundles v W
  · intro g
    have : ∃ j, g ∈ Q j := by
      by_cases hg : g = z
      · exact ⟨r,by simp [Q,hg]⟩
      obtain ⟨j,hj⟩ := u.cover g hg
      refine ⟨j,?_⟩
      by_cases hjr : j = r
      · subst j; simp [Q,hj]
      · unfold Q; rw [change_off hjr]; exact hj
    obtain ⟨j,hj⟩ := this
    exact ⟨σ j,by simpa [W] using hj⟩
  · exact fun i j g hi hj => σ.symm.injective (u.change_unique (Subset.refl _) _ _ g hi hj)
  · intro i j
    change Covers v i (W i) (change P r (insert z (P r)) (σ.symm j))
    by_cases hj : σ.symm j = r
    · rw [hj,change_on]; exact (hW i).2
    · rw [change_off hj]
      exact (u.body _).covers s.nn (hW i).1

/-- Identity seats outside r force the unique excess to be the loose slot. -/
theorem excess (s : Setting v B rank A f h k r) (opt : Optimal v B A h k r P)
    (hbad : (S.biUnion (buyers v (core B) P r (insert z (P r)))).card < S.card) :
    r ∈ S ∧ S.biUnion (buyers v (core B) P r (insert z (P r))) = S.erase r := by
  have hs : S.erase r ⊆ S.biUnion (buyers v (core B) P r (insert z (P r))) := by
    intro i hi
    obtain ⟨hir,his⟩ := mem_erase.mp hi
    refine mem_biUnion.mpr ⟨i,his,mem_buyers.mpr ?_⟩
    have he : bank B A P i = P i := by
      by_cases ha : i ∈ A
      · rw [bank,ite_eq_left ha]
      · rw [bank,ite_eq_right ha,u.fixed i ha hir]
    rw [change_off hir,← he]
    exact ⟨u.bill s i,u.guard s opt i⟩
  have hr : r ∈ S := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at hs
    exact hbad.not_ge (card_le_card hs)
  exact ⟨hr,(eq_of_subset_of_card_le hs (by rw [card_erase_of_mem hr]; omega)).symm⟩

end Stock

/-- Reaching a packet that pays all the active atoms suffices. If it
underpays a deletion, the enlarged packet itself pays all the bills. -/
theorem atom_entry {C : Finset G} (hv : ∀ i g, 0 ≤ v i g)
    (hr : r ∈ S) (eq : S.biUnion (buyers v C P r X) = R) {i j : I}
    (hj : j ∈ S) (hp : ∀ g ∈ C, v i g ≤ value v i (change P r X j)) : i ∈ R := by
  rw [← eq]
  by_cases hc : Covers v i (change P r X j) X
  · exact mem_biUnion.mpr ⟨j,hj,mem_buyers.mpr ⟨hp,hc⟩⟩
  have hle : value v i (change P r X j) ≤ value v i X :=
    le_of_not_ge (fun h => hc (covers_of_whole hv h))
  refine mem_biUnion.mpr ⟨r,hr,mem_buyers.mpr ?_⟩
  rw [change_on]
  exact ⟨fun g hg => (hp g hg).trans hle,covers_of_whole hv le_rfl⟩

namespace Stock
variable (u : Stock v B A h k r P z)
include u

/-- All but at most one of the reached bodies are original singleton
packets. Their real original owners (not the current packet seats) have
no incoming strict edge from beyond the reached set. -/
theorem singleton_contradiction (s : Setting v B rank A f h k r) (hne : R.Nonempty)
    (hcnt : R.card < S.card)
    (hbare : ∀ j ∈ S, Bare (core B) (P j) ∨ (P j).card = 3)
    (hold : ∀ j ∈ S, ∀ m, B m = P j → ∀ i, value v i (B i) ≤ value v i (B m) → i ∈ R) :
    False := by
  classical
  let L := S.filter (fun j => Bare (core B) (P j))
  have h3 (j) (hj : j ∈ S \ L) : (P j).card = 3 := by
    obtain ⟨hjs,hn⟩ := mem_sdiff.mp hj
    exact (hbare j hjs).resolve_left (fun hb => hn (mem_filter.mpr ⟨hjs,hb⟩))
  have hone : (S \ L).card ≤ 1 :=
    card_le_one.mpr (fun j hj k hk => u.one j k (h3 j hj) (h3 k hk))
  have hsum := card_sdiff_add_card_eq_card (show L ⊆ S from filter_subset _ _)
  have hown (j : ↥L) : ∃ m, m ∉ active B ∧ B m = P j := by
    obtain ⟨x,hx,he⟩ := (mem_filter.mp j.2).2
    obtain ⟨m,hxm⟩ := s.old.three.outside x hx
    have hm : m ∉ active B := fun h => hx (sub_core h hxm)
    obtain ⟨y,_,hy⟩ := s.old.three.bare m hm
    rw [hy,mem_singleton] at hxm
    exact ⟨m,hm,by rw [he,hy,hxm]⟩
  choose own hown using hown
  have inj : Function.Injective own := by
    intro i j he
    have hij : P i = P j := (hown i).2.symm.trans ((congrArg B he).trans (hown j).2)
    obtain ⟨x,hx⟩ := (u.body i).ne
    exact Subtype.ext (u.unique _ _ x hx (hij ▸ hx))
  have hor (j : ↥L) (i) (hi : value v i (B i) ≤ value v i (B (own j))) : i ∈ R :=
    hold j (mem_filter.mp j.2).1 (own j) (hown j).2 i hi
  have hsub : L.attach.image own ⊆ R := by
    intro m hm
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    exact hor j _ le_rfl
  have heq : L.attach.image own = R := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injective L.attach inj,card_attach]
    omega
  obtain ⟨m,hm,hsrc⟩ := clear_buy s.old R hne
  rw [← heq] at hm
  obtain ⟨j,_,rfl⟩ := mem_image.mp hm
  obtain ⟨i,hi⟩ := bare_buyer s.old s.nn (hown j).1
  exact hsrc i (hor j i (le_of_lt hi)) hi

/-- A deficient slot set would have precisely one more index than
buyers. The markers force every reached body to be bare except possibly
the one low triple. -/
theorem no_excess (s : Setting v B rank A f h k r) (opt : Optimal v B A h k r P)
    (hbad : (S.biUnion (buyers v (core B) P r (insert z (P r)))).card < S.card) : False := by
  let R := S.erase r
  obtain ⟨hr,he⟩ := u.excess s opt hbad
  have hrn : r ∉ R := notMem_erase _ _
  have hrs : R ⊆ S := erase_subset _ _
  have hc : R.card < S.card := by rw [he] at hbad; exact hbad
  have entry (j) (hj : j ∈ S) (i) (hi : ∀ g ∈ core B, v i g ≤ value v i (P j)) :
      i ∈ R := by
    apply atom_entry s.nn hr he hj
    intro g hg
    by_cases hjr : j = r
    · subst j; rw [change_on]
      exact (hi g hg).trans (value_mono_of_nonnegative v s.nn i (subset_insert _ _))
    · rw [change_off hjr]; exact hi g hg
  have old (j) (hj : j ∈ S) (m) (hm : B m = P j) (i)
      (hi : value v i (B i) ≤ value v i (B m)) : i ∈ R := by
    apply entry j hj i
    rw [← hm]
    exact fun g hg => (s.old.three.paid i g hg).trans hi
  have marks (j) (hj : j ∈ S) (i) (hf : f i ∈ P j) : i ∈ R :=
    entry j hj i (fun g hg => (s.tops.price i g hg).trans (atom_below_whole s.nn le_rfl hf))
  have hne : R.Nonempty := by
    obtain ⟨i,hi⟩ := u.witness
    refine ⟨i,atom_entry s.nn hr he hr ?_⟩
    rw [change_on]
    exact fun g hg => (s.old.three.paid i g hg).trans hi
  have hra : R ⊆ A := by
    by_contra hn
    obtain ⟨i,hi,hn⟩ := not_subset.mp hn
    obtain ⟨j,hj,hs⟩ := clear_buy s.old (R \ A) ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩
    obtain ⟨hjr,hja⟩ := mem_sdiff.mp hj
    have hjn : j ≠ r := fun he => hrn (he ▸ hjr)
    obtain ⟨b,hb⟩ := bare_buyer s.old s.nn (s.pivot.bare j hja hjn)
    have hbr := old j (hrs hjr) j (u.fixed j hja hjn).symm b (le_of_lt hb)
    exact hs b (mem_sdiff.mpr ⟨hbr,s.pivot.closed j hja hjn b hb⟩) hb
  have nok (j) (hj : j ∈ S) : k ∉ P j := by
    obtain ⟨b,hb,hf⟩ := s.krow
    exact fun hk => hb (hra (marks j hj b (hf.symm ▸ hk)))
  have noh (j) (hj : j ∈ S) : h ∉ P j := by
    intro hh
    have har : A ⊆ R := fun i hi => marks j hj i (by rw [s.cut.top i hi]; exact hh)
    obtain ⟨b,hb,hk⟩ := u.k_slot s
    exact nok b (hb.elim (fun he => he.symm ▸ hr) (fun ha => hrs (har ha))) hk
  exact u.singleton_contradiction s hne hc
    (fun j hj => (u.body j).no_marks (noh j hj) (nok j hj)) old

end Stock

/-- The mixed one-sided obstruction without a funded three-pair
foundation is impossible, with no bound on the number of exterior tops. -/
theorem Setting.complete (s : Setting v B rank A f h k r) : ∃ a, IsEFX v a := by
  obtain ⟨P,z,u,opt⟩ := s.optimum
  rcases matchOn_or_violation (buyers v (core B) P r (insert z (P r))) univ with hm | ⟨_,_,hb⟩
  · exact u.realise s hm
  · exact (u.no_excess s opt hb).elim

theorem Cut.foundation_of_mixed (c : Cut (eligible v (core B)) f A h)
    (w : Initial322 v rank B) (hv : ∀ i g, 0 ≤ v i g) (top : Tops v (core B) f)
    (mixed : (univ.image f \ {h}).Nonempty) (hn : ¬∃ a, IsEFX v a) :
    Foundation v (core B) := by
  by_contra hnf
  obtain ⟨k,hk⟩ := mixed
  obtain ⟨r,hr⟩ := c.pivot w
  exact hn (Setting.complete (k := k) (r := r) ⟨w,hv,c,top,hnf,hr,hk⟩)

theorem proper_one_sided {D : Finset I} (w : Initial322 v rank B)
    (hv : ∀ i g, 0 ≤ v i g) (hn : ¬∃ a, IsEFX v a)
    (hn4 : ¬∃ C' P' B', PaidFour v C' P' B') (top : Tops v (core B) f)
    (mixed : 2 ≤ (univ.image f).card)
    (hd : D ⊂ univ) (hh : (D.image f).card = 1)
    (hg : D.card = (D.biUnion (eligible v (core B))).card + 2) :
    Foundation v (core B) := by
  obtain ⟨A,_,h,c⟩ := cut_of_initial w hv hn hn4 hd hh hg
  apply c.foundation_of_mixed w hv top _ hn
  by_contra ht
  have hsub : univ.image f ⊆ {h} := by
    intro g hg
    by_contra hn'
    exact ht ⟨g,mem_sdiff.mpr ⟨hg,hn'⟩⟩
  have := card_le_card hsub
  rw [card_singleton] at this
  omega

#print axioms Stock.no_excess
#print axioms Setting.complete
#print axioms proper_one_sided
end EFXNPlusFive.OneSide
