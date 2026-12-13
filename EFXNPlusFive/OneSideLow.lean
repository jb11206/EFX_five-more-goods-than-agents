import EFXNPlusFive.OneSidePairs

/-!
# The all-low exit [763] without the omission argument

If one active packet sits outside the deficient block, every other
outside row holds a pure label with no buyer inside. Thus a failed offer
to the outside active packet must have a strict buyer inside, by a closed
rotation on the outside. This does not assume the packet is a source.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour Early

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {A : Finset I} {h : G} {f : I → G}
    {rank : I → ℕ} {B : I → Finset G} {p q t : I}

omit [DecidableEq I] in
theorem selected_322 (i : Initial322 v rank B) :
    ∃ d, Selected v d B := by
  obtain ⟨j,hj,_⟩ := i.shape.2
  obtain ⟨d,_,hd⟩ := exists_max_image univ rank ⟨j,mem_univ _⟩
  exact ⟨d,i.toLexSelected.selected (fun k => hd k (mem_univ _))⟩

/-- Name the actual pair owners p,q and triple owner t. -/
theorem old_owners (i : Initial322 v rank B) :
    ∃ p q t, p ≠ q ∧ p ≠ t ∧ q ≠ t ∧ active B = {p,q,t} ∧
      (B p).card = 2 ∧ (B q).card = 2 ∧ (B t).card = 3 := by
  obtain ⟨t,ht,h3,hpair⟩ := i.shape.2
  have hc : ((active B).erase t).card = 2 := by rw [card_erase_of_mem ht,i.shape.1]
  obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hc
  have hp : p ∈ (active B).erase t := by rw [he]; exact mem_insert_self _ _
  have hq : q ∈ (active B).erase t := by rw [he]; exact mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hpt,hpa⟩ := mem_erase.mp hp
  obtain ⟨hqt,hqa⟩ := mem_erase.mp hq
  refine ⟨p,q,t,hpq,hpt,hqt,?_,hpair p hpa hpt,hpair q hqa hqt,h3⟩
  rw [← insert_erase ht,he]
  ext j
  simp only [mem_insert,mem_singleton]
  tauto

namespace Cut
variable (c : Cut (eligible v (core B)) f A h)
include c

/-- The complement, once it contains one active seat, must hold all
excluded singleton labels and no eligible label of A. -/
theorem exterior (i : Initial322 v rank B) (hp : p ∈ active B) (hpa : p ∉ A) :
    (active B).erase p ⊆ A ∧
    (A \ active B).biUnion B = A.biUnion (eligible v (core B)) := by
  have hsub : (A \ active B).biUnion B ⊆ A.biUnion (eligible v (core B)) := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hj
    obtain ⟨g,hg,he⟩ := i.toAdmissible.bare j hn
    rw [he,mem_singleton] at hxj
    subst x
    refine mem_biUnion.mpr ⟨j,ha,mem_eligible.mpr ⟨hg,?_⟩⟩
    intro k hk
    simpa [he,value] using i.three.paid j k hk
  have hc : ((A \ active B).biUnion B).card = (A \ active B).card := by
    rw [i.toAdmissible.card_packets, sum_const_nat (m := 1)]
    · exact Nat.mul_one _
    · intro j hj
      exact i.toAdmissible.bare_of_not_active (mem_sdiff.mp hj).2
  have hinc : A ∩ active B ⊆ (active B).erase p := by
    intro j hj
    obtain ⟨hja,hjb⟩ := mem_inter.mp hj
    exact mem_erase.mpr ⟨fun e => hpa (e ▸ hja),hjb⟩
  have hsc := card_le_card hsub
  have h1 := card_sdiff_add_card_inter A (active B)
  have h2 := card_erase_add_one hp
  have h3 := i.shape.1
  have h4 := c.gap
  have h5 := card_le_card hinc
  have he := eq_of_subset_of_card_le hinc (by omega)
  exact ⟨fun j hj => (mem_inter.mp (show j ∈ A ∩ active B by rw [he]; exact hj)).1,
    eq_of_subset_of_card_le hsub (by omega)⟩

theorem exterior_buyer (i : Initial322 v rank B) (hp : p ∈ active B) (hpa : p ∉ A)
    {j r : I} (hj : j ∉ A) (hjp : j ≠ p)
    (hgt : value v r (B r) < value v r (B j)) : r ∉ A := by
  obtain ⟨hall,hfull⟩ := c.exterior i hp hpa
  have hbare : j ∉ active B := fun hs => hj (hall (mem_erase.mpr ⟨hjp,hs⟩))
  obtain ⟨x,hx,hjX⟩ := i.three.bare j hbare
  have hw : value v r (B r) ≤ v r x := by simpa [hjX,value] using hgt.le
  intro hr
  have he : x ∈ A.biUnion (eligible v (core B)) := mem_biUnion.mpr
    ⟨r,hr,mem_eligible.mpr ⟨hx,fun a ha => (i.three.paid r a ha).trans hw⟩⟩
  rw [← hfull] at he
  obtain ⟨k,hk,hkx⟩ := mem_biUnion.mp he
  have hkj := i.unique k j x hkx (by rw [hjX]; exact mem_singleton_self _)
  exact hj (hkj ▸ (mem_sdiff.mp hk).1)

/-- Any guarded ticket from the outside active seat's stock which is
strictly demanded must be strictly demanded by an inside row. -/
theorem exterior_ticket (i : Initial322 v rank B) (hv : ∀ i g, 0 ≤ v i g)
    (hp : p ∈ active B) (hpa : p ∉ A) {T : Finset G} (hne : T.Nonempty)
    (hlocal : Local B p T) (hg : Guarded v B T) (hw : Wanted v B T) :
    ∃ a ∈ A, value v a (B a) < value v a T := by
  classical
  by_contra hn
  obtain ⟨d,hs⟩ := selected_322 i
  have hfree : (free B).Nonempty := card_pos.mp (by rw [i.lone]; omega)
  have hsrc := hs.sources_active hv hfree
  have hall := (c.exterior i hp hpa).1
  let O := univ \ A
  let U (j : I) := if j = p then T else B j
  have hon : U p = T := ite_eq_left rfl
  have hoff (j) (hj : j ≠ p) : U j = B j := ite_eq_right hj
  have hbuy (j) : ∃ r, j ∈ O → r ∈ O ∧ value v r (B r) < value v r (U j) := by
    by_cases hj : j ∈ O
    · have hja := (mem_sdiff.mp hj).2
      by_cases hjp : j = p
      · obtain ⟨r,hr⟩ := hw
        exact ⟨r,fun _ => ⟨mem_sdiff.mpr ⟨mem_univ _,fun ha => hn ⟨r,ha,hr⟩⟩,
          by rw [hjp,hon]; exact hr⟩⟩
      · have hwj : Wanted v B (B j) := by
          by_contra hbad
          exact hja (hall (mem_erase.mpr ⟨hjp,hsrc (mem_sources.mpr hbad)⟩))
        obtain ⟨r,hr⟩ := hwj
        exact ⟨r,fun _ => ⟨mem_sdiff.mpr ⟨mem_univ _,c.exterior_buyer i hp hpa hja hjp hr⟩,
          by rw [hoff j hjp]; exact hr⟩⟩
    · exact ⟨j,fun h => (hj h).elim⟩
  choose buyer hb using hbuy
  have hl (j) : Local B j (U j) := by
    by_cases hj : j = p
    · rw [hj,hon]; exact hlocal
    · rw [hoff j hj]; exact Local.old B j
  refine hs.no_strict_rotation O ⟨p,mem_sdiff.mpr ⟨mem_univ _,hpa⟩⟩ buyer U
    (fun j hj => (hb j hj).1) ?_ (fun j _ _ hne' _ => (hl j).sep i.toAdmissible hne')
    ?_ (fun j hj => (hb j hj).2) ?_
  · intro j _
    by_cases hj : j = p
    · rw [hj,hon]; exact hne
    · rw [hoff j hj]; exact i.seated j
  · intro j _ k _ hjk
    have hjk' : j ≠ k := fun e => hjk (congrArg buyer e)
    by_cases hj : j = p
    · have hk : k ≠ p := fun e => hjk' (hj.trans e.symm)
      rw [hoff k hk]
      exact (hl j).sep i.toAdmissible hjk'
    · rw [hoff j hj]
      exact ((hl k).sep i.toAdmissible hjk'.symm).symm
  · intro j _
    by_cases hj : j = p
    · rw [hj,hon]; exact hg
    · rw [hoff j hj]; exact fun r => i.efx r j

/-- If the exterior active seat is a pair, a strict inside buyer must
fund an actual pair from its two labels and the spare. -/
theorem exterior_pair (i : Initial322 v rank B) (hv : ∀ i g, 0 ≤ v i g)
    (hp : p ∈ active B) (hpa : p ∉ A) (hp2 : (B p).card = 2)
    {g : G} (hg : g ∈ free B) :
    ∃ a ∈ A, ∃ T ⊆ insert g (B p), FundedPair v (core B) a T ∧
      value v a (B a) < value v a T := by
  obtain ⟨d,hs⟩ := selected_322 i
  obtain ⟨T,ht⟩ := hs.offer hv p hg
  obtain ⟨a,ha,hgt⟩ := c.exterior_ticket i hv hp hpa ht.ne (ht.locality hg) ht.guard ht.want
  have hsub : T ⊆ core B := ht.sub.trans
    (insert_subset (mem_union.mpr (Or.inl hg)) (sub_core hp))
  have hlo : T.card ≠ 1 := by
    intro h1
    obtain ⟨x,hx⟩ := card_eq_one.mp h1
    have hxc := hsub (show x ∈ T by rw [hx]; exact mem_singleton_self _)
    have hle := i.three.paid a x hxc
    exact (not_lt_of_ge hle) (by simpa [hx,value] using hgt)
  have hne := card_pos.mpr ht.ne
  have hle := ht.small
  exact ⟨a,ha,T,ht.sub,⟨by omega,hsub,fun x hx => (i.three.paid a x hx).trans hgt.le⟩,hgt⟩

/-- [763] The all-low possibility is impossible: some h-free pair is
funded in A. This needs no Pareto selection on another domain. -/
theorem inside_support (i : Initial322 v rank B) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ a ∈ A, ∃ X, FundedPair v (core B) a X ∧ h ∉ X := by
  obtain ⟨p,q,_,hpq,_,_,he,hp2,hq2,_⟩ := old_owners i
  have hp : p ∈ active B := by rw [he]; exact mem_insert_self _ _
  have hq : q ∈ active B := by rw [he]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hpair (r) (hr : r ∈ active B) (hr2 : (B r).card = 2) :
      FundedPair v (core B) r (B r) := ⟨hr2,sub_core hr,i.three.paid r⟩
  have hfree : (free B).Nonempty := card_pos.mp (by rw [i.lone]; omega)
  obtain ⟨g,hg⟩ := hfree
  have alt (r s : I) (hrs : r ≠ s) (hr : r ∈ active B) (hs : s ∈ active B)
      (hr2 : (B r).card = 2) (hs2 : (B s).card = 2) (hra : r ∉ A) :
      ∃ a ∈ A, ∃ X, FundedPair v (core B) a X ∧ h ∉ X := by
    have hsa := (c.exterior i hr hra).1 (mem_erase.mpr ⟨hrs.symm,hs⟩)
    by_cases hh : h ∈ B s
    · obtain ⟨a,ha,T,hsub,hT,_⟩ := c.exterior_pair i hv hr hra hr2 hg
      refine ⟨a,ha,T,hT,?_⟩
      intro hm
      rcases mem_insert.mp (hsub hm) with he | hm
      · exact mem_free.mp hg s (he ▸ hh)
      · exact hrs (i.unique r s h hm hh)
    · exact ⟨s,hsa,B s,hpair s hs hs2,hh⟩
  by_cases hpa : p ∈ A
  · by_cases hqa : q ∈ A
    · by_cases hh : h ∈ B p
      · exact ⟨q,hqa,B q,hpair q hq hq2,fun hm => hpq (i.unique p q h hh hm)⟩
      · exact ⟨p,hpa,B p,hpair p hp hp2,hh⟩
    · exact alt q p hpq.symm hq hp hq2 hp2 hqa
  · exact alt p q hpq hp hq hp2 hq2 hpa

/-- A third distinct non-h top forces a paid three-pair foundation on
these very eight goods. -/
theorem top_count (i : Initial322 v rank B) (hv : ∀ i g, 0 ≤ v i g)
    (top : Tops v (core B) f) (hn : ¬ Foundation v (core B)) :
    (univ.image f \ {h}).card ≤ 2 := by
  obtain ⟨a,ha,X,hX,hxh⟩ := c.inside_support i hv
  exact (card_le_card (c.all_tops_in_pair hv i.eight top i.three.eligible_union hn ha hX hxh)).trans
    hX.two.le

theorem three_exterior (i : Initial322 v rank B) (hv : ∀ i g, 0 ≤ v i g)
    (top : Tops v (core B) f) (hk : 3 ≤ (univ.image f \ {h}).card) :
    Foundation v (core B) :=
  Classical.byContradiction (fun hn => (Nat.not_succ_le_self 2) (hk.trans (c.top_count i hv top hn)))

/-- In the two-exterior-label branch the only funded h-free pair inside
is the physical pair consisting exactly of those labels. -/
theorem unique_bridge (i : Initial322 v rank B) (hv : ∀ i g, 0 ≤ v i g)
    (top : Tops v (core B) f) (hn : ¬ Foundation v (core B))
    (hk : (univ.image f \ {h}).card = 2) {a : I} (ha : a ∈ A)
    {X : Finset G} (hx : FundedPair v (core B) a X) (hxh : h ∉ X) :
    X = univ.image f \ {h} :=
  (eq_of_subset_of_card_le
    (c.all_tops_in_pair hv i.eight top i.three.eligible_union hn ha hx hxh)
    (by rw [hk,hx.two])).symm

end Cut

/-- Without a foundation, retaining the two old pairs forces the
triple owner's own chosen maximum into one of them. -/
theorem top_in_old_pairs (i : Initial322 v rank B) (hv : ∀ r g, 0 ≤ v r g)
    (top : Tops v (core B) f) (hn : ¬ Foundation v (core B))
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t) (he : active B = {p,q,t})
    (hp2 : (B p).card = 2) (hq2 : (B q).card = 2) : f t ∈ B p ∪ B q := by
  by_contra ht
  have hp : p ∈ active B := by rw [he]; exact mem_insert_self _ _
  have hq : q ∈ active B := by rw [he]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hle := card_union_le (B p) (B q)
  have hi := card_insert_le (f t) (B p ∪ B q)
  obtain ⟨g,hg,hnot⟩ := loose_label i.eight (insert (f t) (B p ∪ B q)) (by omega)
  have hne : f t ≠ g := fun e => hnot (mem_insert.mpr (Or.inl e.symm))
  have hdis : Disjoint (B p ∪ B q) ({f t,g} : Finset G) := by
    apply disjoint_left.mpr
    intro x hx hm
    rcases mem_insert.mp hm with rfl | heq
    · exact ht hx
    · exact hnot (mem_insert_of_mem (mem_singleton.mp heq ▸ hx))
  have hseat := i.three.pure_seats
  rw [he] at hseat
  exact hn (three_pairs hv hpq hpt hqt hseat ⟨hp2,sub_core hp,i.three.paid p⟩
    ⟨hq2,sub_core hq,i.three.paid q⟩ (top.funds hv hg hne)
    ((Local.old B p).sep i.toAdmissible hpq)
    (Disjoint.mono_left subset_union_left hdis) (Disjoint.mono_left subset_union_right hdis))

/-- For a genuinely mixed profile the homogeneous centre is also in one
of the two old pairs. This statement separates the nonempty exterior
top set from an accidentally homogeneous global profile. -/
theorem Cut.centre_in_old_pairs (c : Cut (eligible v (core B)) f A h)
    (i : Initial322 v rank B) (hv : ∀ r g, 0 ≤ v r g)
    (top : Tops v (core B) f) (hn : ¬ Foundation v (core B))
    (hne : (univ.image f \ {h}).Nonempty)
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t) (he : active B = {p,q,t})
    (hp2 : (B p).card = 2) (hq2 : (B q).card = 2) : h ∈ B p ∪ B q := by
  by_cases hta : t ∈ A
  · rw [← c.top t hta]
    exact top_in_old_pairs i hv top hn hpq hpt hqt he hp2 hq2
  have hp : p ∈ active B := by rw [he]; exact mem_insert_self _ _
  have hq : q ∈ active B := by rw [he]; exact mem_insert_of_mem (mem_insert_self _ _)
  have ht : t ∈ active B := by rw [he]; simp
  have hall := (c.exterior i ht hta).1
  have hpa := hall (mem_erase.mpr ⟨hpt,hp⟩)
  have hqa := hall (mem_erase.mpr ⟨hqt,hq⟩)
  by_contra hmiss
  obtain ⟨k,hk⟩ := hne
  have hkp := c.all_tops_in_pair hv i.eight top i.three.eligible_union hn hpa
    ⟨hp2,sub_core hp,i.three.paid p⟩ (fun hh => hmiss (mem_union.mpr (Or.inl hh))) hk
  have hkq := c.all_tops_in_pair hv i.eight top i.three.eligible_union hn hqa
    ⟨hq2,sub_core hq,i.three.paid q⟩ (fun hh => hmiss (mem_union.mpr (Or.inr hh))) hk
  exact hpq (i.unique p q k hkp hkq)

#print axioms Cut.exterior_ticket
#print axioms Cut.inside_support
#print axioms Cut.three_exterior
#print axioms Cut.centre_in_old_pairs
end EFXNPlusFive.OneSide
