import EFXNPlusFive.HomogeneousCut

/-! Physical reserve construction on a homogeneous deficient cut.
We keep the original packet slots labelled, then use an explicit permutation
from packet slots to their new occupants. No genericity is needed. -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous
open Finset PaidFour Quartet
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P D : Finset I} {B : I → Finset G}
  {h : G} {ρ : I} {f : I → G} {i j r t : I}

def HasReserve (v : I → G → ℝ) (C : Finset G) (h : G) :=
  ∃ ρ P B, Reserve v C h ρ P B

theorem Charged.space (s : Charged v C P B) (hc : C.card = 9) :
    ∃ x ∈ C, ∀ i, x ∉ B i := by
  have hu : (P.biUnion B).card ≤ 8 := by
    rw [card_biUnion (s.distinct _)]
    apply le_trans (sum_le_sum (g := fun _ => (2 : ℕ)) (fun i hi => ?_))
    · simp [s.four]
    · rcases (s.active i hi).1 with e|e <;> omega
  obtain ⟨x,hx,hfree⟩ := exists_mem_notMem_of_card_lt_card (show (P.biUnion B).card < C.card by omega)
  refine ⟨x,hx,fun i hi => ?_⟩
  by_cases ip : i ∈ P
  · exact hfree (mem_biUnion.mpr ⟨i,ip,hi⟩)
  · exact (mem_eligible.mp (s.single ip hi)).1 hx

theorem Charged.extend_one (s : Charged v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hc : C.card = 9) (ip : i ∈ P) (card : (B i).card = 1) :
    ∃ A, Charged v C P A ∧ (∀ j, j ≠ i → A j = B j) ∧
      (P.biUnion B).card < (P.biUnion A).card := by
  obtain ⟨x,hx,free⟩ := s.space hc
  let A := Function.update B i (insert x (B i))
  have same (j : I) (hji : j ≠ i) : A j = B j := Function.update_of_ne hji _ _
  have ai : A i = insert x (B i) := Function.update_self ..
  have sub (j : I) : B j ⊆ A j := by
    by_cases ji : j = i
    · subst j; rw [ai]; exact subset_insert _ _
    rw [same _ ji]
  have own {j : I} {g : G} (hj : g ∈ A j) : g ∈ B j ∨ g = x ∧ j = i := by
    by_cases ji : j = i
    · subst j; rw [ai,mem_insert] at hj; tauto
    rw [same _ ji] at hj
    exact .inl hj
  refine ⟨A,⟨s.four,?_,?_,?_,?_,?_⟩,same,?_⟩
  · intro j jp
    by_cases ji : j = i
    · subst j; rw [ai,card_insert_of_notMem (free i),card]
      exact ⟨Or.inr rfl,insert_subset hx (s.active _ jp).2⟩
    rw [same _ ji]; exact s.active _ jp
  · intro j jn
    rw [same j (fun he => jn (he.symm ▸ ip))]; exact s.bare _ jn
  · intro g hg
    obtain ⟨j,hj⟩ := s.outside _ hg
    exact ⟨j,sub j hj⟩
  · intro j k g hj hk
    rcases own hj with hj'|⟨gx,ji⟩
    · rcases own hk with hk'|⟨gx,ki⟩
      · exact s.unique _ _ _ hj' hk'
      · exact (free j (gx ▸ hj')).elim
    · rcases own hk with hk'|⟨_,ki⟩
      · exact (free k (gx ▸ hk')).elim
      · exact ji.trans ki.symm
  · exact fun j g hg => (s.paid _ _ hg).trans (v_mono v nn j (sub _))
  · apply card_lt_card
    have sub' : P.biUnion B ⊆ P.biUnion A := by
      intro g hg
      obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hg
      exact mem_biUnion.mpr ⟨j,hj,sub _ hj'⟩
    refine (ssubset_iff_of_subset sub').mpr ⟨x,mem_biUnion.mpr ⟨i,ip,?_⟩,?_⟩
    · rw [ai]; exact mem_insert_self _ _
    · intro he
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
      exact free _ hj

theorem Charged.pad (s : Charged v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hc : C.card = 9) (rp : ρ ∈ P) (held : B ρ = {h}) :
    HasReserve v C h := by
  classical
  let S := univ.filter fun A => Charged v C P A ∧ A ρ = {h}
  have sb : B ∈ S := mem_filter.mpr ⟨mem_univ _,s,held⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image S (fun A => (P.biUnion A).card) ⟨B,sb⟩
  obtain ⟨sa,ar⟩ := (mem_filter.mp ha).2
  refine ⟨ρ,P,A,sa,rp,ar,?_⟩
  intro i ip inr
  rcases (sa.active _ ip).1 with e|e
  · obtain ⟨A',sa',same,gain⟩ := sa.extend_one nn hc ip e
    exact (not_lt_of_ge (hmax _ (mem_filter.mpr ⟨mem_univ _,sa',
      (same ρ inr.symm).trans ar⟩)) gain).elim
  · exact e

/-- Replace selected active slots by distinct tops.  All other slots keep
their *original physical contents*, not an equivalent-priced proxy.
The permutation points from old slots to new occupants. -/
theorem retop (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hc : C.card = 9) (hf : ∀ i, Top v C i (f i))
    (σ : Equiv.Perm I) (R : Finset I) (sub : R ⊆ P)
    (inj : Set.InjOn (f ∘ σ) (↑R : Set I))
    (dis : ∀ i ∈ R, ∀ j ∈ P, j ∉ R → f (σ i) ∉ B j)
    (keep : ∀ j ∉ R, ∀ g ∈ C, v (σ j) g ≤ value v (σ j) (B j))
    (hr : r ∈ R) (e : f (σ r) = h) :
    HasReserve v C h := by
  let A (i : I) := if σ.symm i ∈ R then ({f i} : Finset G) else B (σ.symm i)
  have on (i : I) (hi : i ∈ R) : A (σ i) = {f (σ i)} := by simp [A,hi]
  have off (i : I) (hi : i ∉ R) : A (σ i) = B i := by simp [A,hi]
  have mem (i : I) : σ i ∈ P.image σ ↔ i ∈ P := by simp
  have against (i j : I) (hi : i ∈ R) (hj : j ∉ R) : f (σ i) ∉ B j := by
    by_cases jp : j ∈ P
    · exact dis i hi j jp hj
    · exact fun hm => jp ((s.mem_active_iff hm).mp (hf (σ i)).1)
  have c : Charged v C (P.image σ) A := by
    refine ⟨(card_image_of_injective P σ.injective).trans s.four,?_,?_,?_,?_,?_⟩
    · intro j
      obtain ⟨i,rfl⟩ := σ.surjective j
      rw [mem]
      intro ip
      by_cases ir : i ∈ R
      · rw [on i ir]; exact ⟨Or.inl (card_singleton _),singleton_subset_iff.mpr (hf _).1⟩
      · rw [off i ir]; exact (charged s).active i ip
    · intro j
      obtain ⟨i,rfl⟩ := σ.surjective j
      rw [mem]
      intro ip
      rw [off i (fun h => ip (sub h))]; exact s.bare i ip
    · intro g ng
      obtain ⟨i,hi⟩ := s.outside _ ng
      have ir : i ∉ R := fun h => ng ((s.pair _ (sub h)).2 hi)
      exact ⟨σ i,by rwa [off i ir]⟩
    · intro u w g
      obtain ⟨i,rfl⟩ := σ.surjective u
      obtain ⟨j,rfl⟩ := σ.surjective w
      intro gi gj
      apply congrArg σ
      by_cases ir : i ∈ R
      · rw [on i ir,mem_singleton] at gi
        by_cases jr : j ∈ R
        · rw [on j jr,mem_singleton] at gj
          exact inj ir jr (gi.symm.trans gj)
        · rw [off j jr,gi] at gj
          exact (against i j ir jr gj).elim
      · rw [off i ir] at gi
        by_cases jr : j ∈ R
        · rw [on j jr,mem_singleton] at gj
          rw [gj] at gi
          exact (against j i jr ir gi).elim
        · rw [off j jr] at gj
          exact s.unique i j g gi gj
    · intro j g hg
      obtain ⟨i,rfl⟩ := σ.surjective j
      by_cases ir : i ∈ R
      · rw [on i ir,v_one]; exact (hf _).2 _ hg
      · rw [off i ir]; exact keep i ir g hg
  exact c.pad nn hc ((mem _).mpr (sub hr)) (by rw [on _ hr,e])

theorem strip (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hc : C.card = 9) (hf : ∀ i, Top v C i (f i))
    (rp : r ∈ P) (e : f r = h)
    (dis : ∀ j ∈ P, h ∈ B j → j = r) : HasReserve v C h := by
  refine retop s nn hc hf (Equiv.refl I) {r} (singleton_subset_iff.mpr rp)
    ?_ ?_ (fun j _ => s.paid j) (mem_singleton_self _) e
  · simp
  · intro i hi j jp nj
    rw [mem_singleton] at hi
    subst i
    exact fun hg => nj (mem_singleton.mpr (dis _ jp (e ▸ hg)))

theorem choose_slot (s : PaidFour v C P B) (d : Cut v C D h) (g : G) :
    ∃ r ∈ P ∩ D, ∀ j ∈ P ∩ D, g ∈ B j → j = r := by
  by_cases he : ∃ r ∈ P ∩ D, g ∈ B r
  · obtain ⟨r,hr,hg⟩ := he
    exact ⟨r,hr,fun j _ hj => s.unique _ _ _ hj hg⟩
  have h2 := ((charged s).confinement d).1
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (P ∩ D).card by omega)
  exact ⟨r,hr,fun j hj hgj => (he ⟨j,hj,hgj⟩).elim⟩

theorem retop_two (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hc : C.card = 9) (hf : ∀ i, Top v C i (f i))
    (σ : Equiv.Perm I) (ip : i ∈ P) (rp : r ∈ P) (e : f (σ r) = h)
    (ne : f (σ i) ≠ h)
    (dis : ∀ j ∈ P, h ∈ B j ∨ f (σ i) ∈ B j → j = i ∨ j = r)
    (keep : ∀ j, j ≠ i → j ≠ r → ∀ g ∈ C, v (σ j) g ≤ value v (σ j) (B j)) :
    HasReserve v C h := by
  refine retop s nn hc hf σ {i,r} (insert_subset ip (singleton_subset_iff.mpr rp))
    ?_ ?_ ?_ (mem_insert_of_mem (mem_singleton_self _)) e
  · rw [coe_insert, coe_singleton, Set.injOn_pair]
    exact fun he => (ne (he.trans e)).elim
  · intro k hk j jp nj hmem
    apply nj
    simp only [mem_insert,mem_singleton] at hk ⊢
    apply dis _ jp
    rcases hk with rfl|rfl
    · exact Or.inr hmem
    · rw [e] at hmem; exact Or.inl hmem
  · intro j nj
    simp only [mem_insert,mem_singleton,not_or] at nj
    exact keep j nj.1 nj.2

/-- If no reserve can be stripped or retopped, the exterior has exactly
two charged rows.  One owns h, the other owns the first row's marked top. -/
theorem collision (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hc : C.card = 9) (hf : ∀ i, Top v C i (f i))
    (d : Cut v C D h) (same : ∀ i ∈ D, f i = h)
    (block : ¬HasReserve v C h) :
    ∃ i ∈ P \ D, ∃ j ∈ P \ D, i ≠ j ∧ h ∈ B i ∧ f i ≠ h ∧ f i ∈ B j ∧
      P \ D = {i,j} := by
  have held : ∃ i ∈ P \ D, h ∈ B i := by
    by_contra hn
    obtain ⟨r,hr,owner⟩ := choose_slot s d h
    obtain ⟨rp,rd⟩ := mem_inter.mp hr
    apply block
    apply strip s nn hc hf rp (same _ rd)
    intro j jp hj
    exact owner _ (mem_inter.mpr ⟨jp,by_contra fun nd => hn ⟨j,mem_sdiff.mpr ⟨jp,nd⟩,hj⟩⟩) hj
  obtain ⟨i,hi,ih⟩ := held
  have ip := (mem_sdiff.mp hi).1
  have ne : f i ≠ h := fun he => block (strip s nn hc hf ip he (fun j _ hj => s.unique _ _ _ hj ih))
  have other : ∃ j ∈ P \ D, i ≠ j ∧ f i ∈ B j := by
    by_contra hn
    obtain ⟨r,hr,owner⟩ := choose_slot s d (f i)
    obtain ⟨rp,rd⟩ := mem_inter.mp hr
    apply block
    refine retop_two s nn hc hf (Equiv.refl I) ip rp (same _ rd) ne ?_ (fun j _ _ => s.paid j)
    intro j jp hj
    rcases hj with hj|hj
    · exact Or.inl (s.unique _ _ _ hj ih)
    · by_cases ji : j = i
      · exact Or.inl ji
      by_cases jd : j ∈ D
      · exact Or.inr (owner _ (mem_inter.mpr ⟨jp,jd⟩) hj)
      · exact (hn ⟨j,mem_sdiff.mpr ⟨jp,jd⟩,Ne.symm ji,hj⟩).elim
  obtain ⟨j,hj,ij,jf⟩ := other
  refine ⟨i,hi,j,hj,ij,ih,ne,jf,?_⟩
  symm
  exact eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
    (by rw [card_pair ij]; exact ((charged s).confinement d).2)

/-- Whenever one of the two exterior roots can be exposed while the other
keeps the obstructing top, the newly exposed occupant must also have this
same top.  In particular it cannot be given h. -/
theorem forced (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hc : C.card = 9) (hf : ∀ i, Top v C i (f i))
    (d : Cut v C D h) (same : ∀ i ∈ D, f i = h) (block : ¬HasReserve v C h)
    (hi : i ∈ P \ D) (hj : j ∈ P \ D) (ij : i ≠ j)
    (σ : Equiv.Perm I) (fixed : ∀ k ∈ P ∩ D, σ k = k)
    (keep : ∀ k, k ≠ i → k ≠ j → ∀ g ∈ C, v (σ k) g ≤ value v (σ k) (B k))
    (ne : f (σ i) ≠ h)
    (dis : ∀ k ∈ P, h ∈ B k ∨ f (σ i) ∈ B k → k = i ∨ k = j) :
    f (σ j) = f (σ i) := by
  by_contra ng
  apply block
  obtain ⟨ip,inD⟩ := mem_sdiff.mp hi
  obtain ⟨jp,jnD⟩ := mem_sdiff.mp hj
  by_cases gh : f (σ j) = h
  · exact retop_two s nn hc hf σ ip jp gh ne dis keep
  obtain ⟨r,hr,owner⟩ := choose_slot s d (f (σ j))
  obtain ⟨rp,rd⟩ := mem_inter.mp hr
  have e : f (σ r) = h := by rw [fixed _ hr,same _ rd]
  refine retop s nn hc hf σ {r,i,j} (insert_subset rp (insert_subset ip
    (singleton_subset_iff.mpr jp))) ?_ ?_ ?_ (mem_insert_self _ _) e
  · have rn : r ∉ ({i,j} : Set I) := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
      exact ⟨fun he => inD (he ▸ rd),fun he => jnD (he ▸ rd)⟩
    rw [coe_insert,coe_insert,coe_singleton,Set.injOn_insert rn,Set.injOn_pair]
    refine ⟨fun he => (ng he.symm).elim,?_⟩
    intro hm
    obtain ⟨k,hk,hk'⟩ := hm
    rcases hk with rfl|hk
    · exact ne (hk'.trans e)
    · have kj : k = j := hk
      subst k
      exact gh (hk'.trans e)
  · intro k hk l lp ln hl
    simp only [mem_insert,mem_singleton] at hk ln
    apply ln
    rcases hk with hk|hk|hk <;> subst k
    · rw [e] at hl; exact Or.inr (dis l lp (Or.inl hl))
    · exact Or.inr (dis l lp (Or.inr hl))
    · by_cases ld : l ∈ D
      · exact Or.inl (owner _ (mem_inter.mpr ⟨lp,ld⟩) hl)
      · have hsub : ({i,j} : Finset I) ⊆ P \ D := insert_subset hi (singleton_subset_iff.mpr hj)
        have eq := eq_of_subset_of_card_le hsub
          (by rw [card_pair ij]; exact ((charged s).confinement d).2)
        have mem : l ∈ ({i,j} : Finset I) := by rw [eq]; exact mem_sdiff.mpr ⟨lp,ld⟩
        exact Or.inr (by simpa using mem)
  · intro k nk
    simp only [mem_insert,mem_singleton,not_or] at nk
    exact keep k nk.2.1 nk.2.2

/-- Bare-successor graph. Maximise only with the same set of four charged
rows. Thus the exterior exposure does not need any strictness of prices. -/
def Arrow (v : I → G → ℝ) (P : Finset I) (B : I → Finset G) (i j : I) : Prop :=
  j ∉ P ∧ value v i (B i) < value v i (B j)

theorem arrange (s : PaidFour v C P B) :
    ∃ A, PaidFour v C P A ∧ Clear (Arrow v P A) := by
  classical
  let opts := univ.filter (PaidFour v C P)
  obtain ⟨A,hA,mx⟩ := exists_max_image opts (fun A => ∑ i, value v i (A i))
    ⟨B,mem_filter.mpr ⟨mem_univ _,s⟩⟩
  have a := (mem_filter.mp hA).2
  refine ⟨A,a,clear_of_no_rotation ?_⟩
  intro σ step gain
  have fixed (i : I) (ip : i ∈ P) : σ i = i := by
    obtain ⟨j,hj⟩ := σ.surjective i
    rcases step j with h|h
    · have ji := h.symm.trans hj; rwa [← ji]
    · exact (h.1 (hj.symm ▸ ip)).elim
  have keep (i : I) : σ i ∈ P ↔ i ∈ P := by
    constructor
    · intro hi
      have ie : σ i = i := σ.injective (fixed _ hi)
      rwa [ie] at hi
    · intro hi
      rwa [fixed _ hi]
  have weak (i : I) : value v i (A i) ≤ value v i (A (σ i)) := by
    rcases step i with h|h
    · rw [h]
    · exact h.2.le
  obtain ⟨i,hi⟩ := gain
  exact (not_lt_of_ge (mx _ (mem_filter.mpr ⟨mem_univ _,a.reseat σ keep weak⟩)))
    (sum_lt_sum (fun i _ => weak i) ⟨i,mem_univ _,hi.2⟩)

theorem origin_out (s : PaidFour v C P B) (d : Cut v C D h)
    (sat : (P \ D).card = 2) (p : Walk (Arrow v P B) r t) (out : t ∉ D) :
    r ∉ D := by
  induction p with
  | refl => exact out
  | @tail a b _ ab ih =>
    apply ih
    intro ad
    obtain ⟨g,ng,be⟩ := s.bare b ab.1
    have gt : value v a (B a) < v a g := by simpa [be,value] using ab.2
    have he : g ∈ eligible v C a := mem_eligible.mpr
      ⟨ng,fun x hx => (s.paid _ _ hx).trans gt.le⟩
    have hd := ((charged s).split d sat).2.1
    have gm : g ∈ (D \ P).biUnion B := by
      rw [hd]
      exact mem_biUnion.mpr ⟨a,ad,he⟩
    obtain ⟨k,hk,hkg⟩ := mem_biUnion.mp gm
    have bk := s.unique b k g (by rw [be]; exact mem_singleton_self _) hkg
    exact out (bk.symm ▸ (mem_sdiff.mp hk).1)

/-- Any chosen outside row can take the place of one of the two original
outside roots. The other root, every D slot, and every paid floor on the
retained slots are accounted for explicitly. -/
theorem expose (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) (clr : Clear (Arrow v P B))
    (d : Cut v C D h) (sat : (P \ D).card = 2) (out : t ∉ D) :
    ∃ r ∈ P \ D, ∃ σ : Equiv.Perm I, σ r = t ∧
      (∀ k ∈ D, σ k = k) ∧ (∀ k ∈ P, k ≠ r → σ k = k) ∧
      (∀ k, k ≠ r → ∀ g ∈ C, v (σ k) g ≤ value v (σ k) (B k)) := by
  obtain ⟨r,src,path⟩ := source_path clr t
  have rn := origin_out s d sat path out
  have rp : r ∈ P := by
    by_contra rb
    exact no (s.append_bare nn hex rb (fun i => le_of_not_gt fun lt => src i ⟨rb,lt⟩))
  obtain ⟨p,hp⟩ := route clr path
  refine ⟨r,mem_sdiff.mpr ⟨rp,rn⟩,p.symm,by rw [← hp.endslot,Equiv.symm_apply_apply],?_,?_,?_⟩
  · intro k kd
    have fix : p k = k := by
      by_contra ne
      exact origin_out s d sat (hp.along k ne).2 out kd
    exact p.injective (by rw [p.apply_symm_apply,fix])
  · intro k kp kr
    have nt : p.symm k ≠ t := by
      intro e
      exact kr (by rw [← hp.endslot,← e,p.apply_symm_apply])
    have hs := hp.loose (p.symm k) nt
    rw [p.apply_symm_apply] at hs
    exact (hs.resolve_right (fun h => h.1 kp)).symm
  · intro k kr g hg
    have nt : p.symm k ≠ t := by
      intro e
      exact kr (by rw [← hp.endslot,← e,p.apply_symm_apply])
    have hs := hp.loose (p.symm k) nt
    rw [p.apply_symm_apply] at hs
    rcases hs with h|h
    · rw [← h]; exact s.paid _ _ hg
    · exact (s.paid _ _ hg).trans h.2.le

/-- The collision cannot be circumvented by simply declaring a new floor.
This statement requires every retained physical packet to cover its
recipient's active atoms, and records the precise eligible cut that results. -/
theorem shared (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) (clr : Clear (Arrow v P B))
    (hf : ∀ i, Top v C i (f i)) (d : Cut v C D h) (same : ∀ i ∈ D, f i = h)
    (block : ¬HasReserve v C h) :
    ∃ a, Cut v C (univ \ D) a ∧ HasReserve v C a := by
  have hc := s.card_active hex
  obtain ⟨i,hi,j,hj,ij,ih,ne,jf,eq⟩ := collision s nn hc hf d same block
  have sat : (P \ D).card = 2 := by rw [eq,card_pair ij]
  have di (k : I) (_kp : k ∈ P) (hk : h ∈ B k ∨ f i ∈ B k) : k = i ∨ k = j := by
    rcases hk with hk|hk
    · exact Or.inl (s.unique _ _ _ hk ih)
    · exact Or.inr (s.unique _ _ _ hk jf)
  have fj : f j = f i := forced s nn hc hf d same block hi hj ij (Equiv.refl I)
    (fun _ _ => rfl) (fun k _ _ => s.paid k) ne di
  have rule (r : I) (hr : r ∈ P \ D) (σ : Equiv.Perm I)
      (fix : ∀ k ∈ D ∩ P, σ k = k)
      (keepP : ∀ k ∈ P, k ≠ r → σ k = k)
      (keep : ∀ k, k ≠ r → ∀ g ∈ C, v (σ k) g ≤ value v (σ k) (B k)) :
      f (σ r) = f i := by
    rw [inter_comm] at fix
    rw [eq,mem_insert,mem_singleton] at hr
    rcases hr with hr|hr <;> subst r
    · have e : f (σ j) = f i := by rw [keepP _ (mem_sdiff.mp hj).1 ij.symm,fj]
      rw [← e]
      refine forced s nn hc hf d same block hj hi ij.symm σ fix
        (fun k _ ki => keep k ki) (e ▸ ne) ?_
      rw [e]
      exact fun k kp hk => (di _ kp hk).symm
    · have e : f (σ i) = f i := by rw [keepP _ (mem_sdiff.mp hi).1 ij]
      rw [← e]
      refine forced s nn hc hf d same block hi hj ij σ fix
        (fun k _ kj => keep k kj) (e ▸ ne) ?_
      rw [e]
      exact di
  have exterior (t : I) (nt : t ∉ D) : f t = f i := by
    obtain ⟨r,hr,σ,rt,fix,keepP,keep⟩ := expose s nn hex no clr d sat nt
    rw [← rt]
    exact rule r hr σ (fun k hk => fix k (mem_inter.mp hk).1) keepP keep
  obtain ⟨_,dh,oh⟩ := (charged s).split d sat
  have blocked (t : I) (nt : t ∉ D) (x : G) (xt : x ∈ eligible v C t)
      (xd : x ∈ D.biUnion (eligible v C)) : False := by
    rw [← dh] at xd
    obtain ⟨u,hu,xu⟩ := mem_biUnion.mp xd
    obtain ⟨ud,unp⟩ := mem_sdiff.mp hu
    obtain ⟨b,_,ub⟩ := s.bare u unp
    rw [ub,mem_singleton] at xu
    subst b
    obtain ⟨r,hr,σ,rt,fix,keepP,keep⟩ := expose s nn hex no clr d sat nt
    obtain ⟨rp,rnd⟩ := mem_sdiff.mp hr
    let τ := (Equiv.swap r u).trans σ
    have tr : τ r = u := by simp [τ,fix u ud]
    have tu : τ u = t := by simp [τ,rt]
    have away (k : I) (kr : k ≠ r) (ku : k ≠ u) : τ k = σ k := by
      simp [τ,Equiv.swap_apply_of_ne_of_ne kr ku]
    have forced' : f (τ r) = f i := by
      refine rule r hr τ ?_ ?_ ?_
      · intro k hk
        obtain ⟨kd,kp⟩ := mem_inter.mp hk
        rw [away k (fun e => rnd (e ▸ kd)) (fun e => unp (e ▸ kp)),fix _ kd]
      · intro k kp kr
        rw [away k kr (fun e => unp (e ▸ kp)),keepP _ kp kr]
      · intro k kr g hg
        by_cases ku : k = u
        · subst k
          rw [tu,ub,v_one]
          exact (mem_eligible.mp xt).2 _ hg
        · rw [away k kr ku]
          exact keep _ kr _ hg
    rw [tr,same _ ud] at forced'
    exact ne forced'.symm
  have sub : (univ \ D).biUnion (eligible v C) ⊆ (univ \ (D ∪ P)).biUnion B := by
    rw [oh]
    intro x hx
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_eligible.mp xt).1⟩,
      blocked t (mem_sdiff.mp ht).2 x xt⟩
  refine ⟨f i,⟨?_,?_⟩,?_⟩
  · intro t ht
    rw [← exterior t (mem_sdiff.mp ht).2]; exact hf _
  · have co := (charged s).inside_count (univ \ D)
    have h1 : (univ \ D) \ P = univ \ (D ∪ P) := by ext; simp
    have h2 : P ∩ (univ \ D) = P \ D := by ext; simp
    rw [h1,h2,sat] at co
    exact (Nat.add_le_add_right (card_le_card sub) _).trans co.le
  · exact strip s nn hc hf (mem_sdiff.mp hj).1 fj (fun k _ hk => s.unique _ _ _ hk jf)

/-- The homogeneous deficient block yields a real reserve, possibly
switching to the complementary block and its own common top. -/
theorem remount (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (hf : ∀ i, Top v C i (f i)) (d : Cut v C D h) (same : ∀ i ∈ D, f i = h) :
    ∃ E a, Cut v C E a ∧ HasReserve v C a := by
  by_cases exist : HasReserve v C h
  · exact ⟨D,h,d,exist⟩
  obtain ⟨A,sa,clr⟩ := arrange s
  exact ⟨univ \ D, shared sa nn hex no clr hf d same exist⟩

/-- No prechosen mark is needed. The maximum is taken on the actual
nine active labels and is allowed to tie with other maxima. -/
theorem from_cut (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) (d : Cut v C D h) :
    ∃ E a, Cut v C E a ∧ HasReserve v C a := by
  have hne : C.Nonempty := card_pos.mp (by rw [s.card_active hex]; decide)
  have choose (i : I) : ∃ a, Top v C i a ∧ (i ∈ D → a = h) := by
    by_cases id : i ∈ D
    · exact ⟨h,d.common i id,fun _ => rfl⟩
    obtain ⟨a,ha,ha'⟩ := exists_max_image C (v i) hne
    exact ⟨a,⟨ha,ha'⟩,fun hd => (id hd).elim⟩
  choose f hf using choose
  exact remount s nn hex no (f:=f) (fun i => (hf i).1) d (fun i => (hf i).2)

/-- Exact remaining alternative when no complete allocation yet exists.
The reserve is *constructed* here, not assumed as part of the cut. -/
theorem actual_reserve (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5) (d : Cut v C D h) :
    (∃ a : OwnerMap I G, IsEFX v a) ∨
    ∃ E a ρ Q A, Cut v C E a ∧ Reserve v C a ρ Q A ∧
      ((lowRows v C Q a).card ≤ 1 ∨ Protected v C E a ρ Q A) := by
  by_cases done : ∃ a : OwnerMap I G, IsEFX v a
  · exact Or.inl done
  obtain ⟨E,a,cut,ρ,Q,A,r⟩ := from_cut s nn hex done d
  exact Or.inr ⟨E,a,ρ,Q,A,cut,r,r.low_or_protected cut⟩

end
#print axioms expose
#print axioms remount
#print axioms actual_reserve
end EFXNPlusFive.Homogeneous

