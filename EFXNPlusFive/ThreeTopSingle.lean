import EFXNPlusFive.ThreeTopBlocks

/-!
# The independent one-ticket operation

Regard one slot as offering either of two padded pairs, with utility
equal to the larger of their two values at each row. A weakly improving
permutation has a source for these virtual utilities. Put the best pair
at its actual recipient and attach the spare to the source. If the
source is the ticket itself, both mixed heads are therefore already paid.
-/

namespace EFXNPlusFive.ThreeTop
open Finset

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {p : I → ℝ} {C D : Finset G} {P K : Finset I}
  {f b : I → G} {seed : I → Finset G} {i j k r t a : I}
  {L : I → Finset I} {E : I → Finset G} {x y z : G}

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem pair_head (hx : v r x ≤ p r) (hy : v r y ≤ p r) (h0 : 0 ≤ p r)
    (g : G) (hg : g ∈ ({x,y} : Finset G)) : value v r (({x,y} : Finset G).erase g) ≤ p r := by
  by_cases hxy : x = y
  · subst y
    simp only [pair_eq_singleton,mem_singleton] at hg
    simp [hg,value,h0]
  rcases mem_insert.mp hg with rfl | he
  · simpa [hxy,value] using hy
  rw [mem_singleton.mp he]
  simpa [hxy,Ne.symm hxy,value] using hx

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem triple_head (hv : ∀ k g, 0 ≤ v k g)
    (hxy : value v r {x,y} ≤ p r) (hxz : value v r {x,z} ≤ p r)
    (hyz : value v r {y,z} ≤ p r)
    (g : G) (hg : g ∈ ({x,y,z} : Finset G)) :
    value v r (({x,y,z} : Finset G).erase g) ≤ p r := by
  rcases mem_insert.mp hg with rfl | hm
  · exact (value_mono_of_nonnegative v hv r (by
      intro a ha; simp only [mem_erase,mem_insert,mem_singleton] at ha ⊢; tauto)).trans hyz
  rcases mem_insert.mp hm with rfl|hm
  · exact (value_mono_of_nonnegative v hv r (by
      intro a ha; simp only [mem_erase,mem_insert,mem_singleton] at ha ⊢; tauto)).trans hxz
  rw [mem_singleton.mp hm]
  exact (value_mono_of_nonnegative v hv r (by
    intro a ha; simp only [mem_erase,mem_insert,mem_singleton] at ha ⊢; tauto)).trans hxy

/-- A marked slot i and a (possibly identical) source slot a. -/
def slot (b : I → G) (i a : I) (x y : G) (j : I) : Finset G :=
  if j = a then insert y (if j = i then {b j,x} else {b j})
  else if j = i then {b j,x} else {b j}

omit [Fintype I] [Fintype G] in
theorem mem_slot {g : G} :
    g ∈ slot b i a x y j ↔ g = b j ∨ (j = i ∧ g = x) ∨ (j = a ∧ g = y) := by
  unfold slot
  split_ifs <;> simp only [mem_insert,mem_singleton] <;> tauto

omit [Fintype I] [Fintype G] in
theorem slot_unique (hinj : Function.Injective b)
    (hx : ∀ k ∈ K, b k ≠ x) (hy : ∀ k ∈ K, b k ≠ y) (hne : x ≠ y)
    (hj : j ∈ K) (hk : k ∈ K) {g : G} (hjg : g ∈ slot b i a x y j)
    (hkg : g ∈ slot b i a x y k) : j = k := by
  rcases mem_slot.mp hjg with rfl|⟨he,rfl⟩|⟨he,rfl⟩ <;>
    rcases mem_slot.mp hkg with hm|⟨hr,hm⟩|⟨hr,hm⟩
  · exact hinj hm
  · exact False.elim (hx _ hj hm)
  · exact False.elim (hy _ hj hm)
  · exact False.elim (hx _ hk hm.symm)
  · exact he.trans hr.symm
  · exact False.elim (hne hm)
  · exact False.elim (hy _ hk hm.symm)
  · exact False.elim (hne hm.symm)
  exact he.trans hr.symm

omit [Fintype I] [Fintype G] in
theorem slot_labels (hi : i ∈ K) (ha : a ∈ K)
    (σ : Equiv.Perm I) (hm : ∀ k, σ k ∈ K ↔ k ∈ K) :
    K.biUnion (fun r => slot b i a x y (σ r)) =
      (K.erase i).image b ∪ {b i,x,y} := by
  have hown (k : I) (hk : k ∈ K) (g : G) (hg : g ∈ slot b i a x y k) :
      g ∈ K.biUnion (fun r => slot b i a x y (σ r)) :=
    mem_biUnion.mpr ⟨σ.symm k,(hm _).mp (by simpa using hk),by simpa using hg⟩
  ext g
  constructor
  · intro hg
    obtain ⟨r,hr,he⟩ := mem_biUnion.mp hg
    rcases mem_slot.mp he with rfl|⟨_,rfl⟩|⟨_,rfl⟩
    · by_cases h : σ r = i
      · simp [h]
      exact mem_union_left _ (mem_image_of_mem _ (mem_erase.mpr ⟨h,(hm _).mpr hr⟩))
    · simp
    simp
  intro hg
  rcases mem_union.mp hg with hg|hg
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    exact hown j (mem_of_mem_erase hj) _ (mem_slot.mpr (Or.inl rfl))
  rcases mem_insert.mp hg with rfl|hg
  · exact hown i hi _ (mem_slot.mpr (Or.inl rfl))
  rcases mem_insert.mp hg with rfl|hg
  · exact hown i hi _ (mem_slot.mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  exact hown a ha _ (mem_slot.mpr (Or.inr (Or.inr ⟨rfl,mem_singleton.mp hg⟩)))

omit [Fintype I] [Fintype G] in
theorem slot_head (hv : ∀ i g, 0 ≤ v i g)
    (hx : v r x ≤ p r) (hy : v r y ≤ p r) (hn : v r (b i) ≤ p r)
    (ha : v r (b a) ≤ p r)
    (ht : a = i → value v r {b i,x} ≤ p r ∧ value v r {b i,y} ≤ p r ∧
      value v r {x,y} ≤ p r)
    (j : I) (g : G) (hg : g ∈ slot b i a x y j) :
    value v r ((slot b i a x y j).erase g) ≤ p r := by
  have h0 := (hv r x).trans hx
  by_cases hj : j = a
  · subst j
    by_cases hi : a = i
    · obtain ⟨hm,hl,hp⟩ := ht hi
      subst a
      have he : slot b i i x y i = {b i,x,y} := by
        ext z; simp only [mem_slot,mem_insert,mem_singleton]; tauto
      rw [he] at hg ⊢
      exact triple_head hv hm hl hp g hg
    have he : slot b i a x y a = {y,b a} := by simp [slot,hi]
    rw [he] at hg ⊢
    exact pair_head hy ha h0 g hg
  by_cases hi : j = i
  · subst j
    have he : slot b i a x y i = {b i,x} := by simp [slot,hj]
    rw [he] at hg ⊢
    exact pair_head hn hx h0 g hg
  have he : slot b i a x y j = {b j} := by simp [slot,hj,hi]
  rw [he,mem_singleton] at hg
  rw [he,hg,erase_singleton]
  simpa [value] using h0

noncomputable def virtualPrice (v : I → G → ℝ) (b : I → G) (i : I)
    (x y : G) (r j : I) : ℝ :=
  if j = i then max (value v r {b i,x}) (value v r {b i,y}) else v r (b j)

omit [Fintype I] [Fintype G] in
theorem slot_value (hv : ∀ i g, 0 ≤ v i g)
    (chooseX : j = i → value v r {b i,y} ≤ value v r {b i,x}) :
    virtualPrice v b i x y r j ≤ value v r (slot b i a x y j) := by
  by_cases h : j = i
  · subst j
    rw [virtualPrice,ite_eq_left rfl,max_eq_left (chooseX rfl)]
    apply value_mono_of_nonnegative v hv
    intro g hg
    rcases mem_insert.mp hg with hm|hm
    · exact mem_slot.mpr (Or.inl hm)
    exact mem_slot.mpr (Or.inr (Or.inl ⟨rfl,mem_singleton.mp hm⟩))
  rw [virtualPrice,ite_eq_right h]
  exact single_le_sum (fun g _ => hv r g) (mem_slot.mpr (Or.inl rfl))

theorem Scene.one_ticket_ordered (s : Scene v C P f seed b L E) (hi : i ∈ P)
    (hx : x ∈ C \ P.image f) (hy : y ∈ C \ P.image f) (hne : x ≠ y)
    (floor : ∀ r g, g ∈ C → v r g ≤ p r)
    (inner : ∀ r ∈ block L i, p r ≤ v r (f r))
    (pad : ∀ r, value v r {x,y} ≤ p r)
    (outer : ∀ r ∈ L i, value v r {f i,x} ≤ p r ∧ value v r {f i,y} ≤ p r)
    (σ : Equiv.Perm I) (hm : ∀ k, σ k ∈ block L i ↔ k ∈ block L i)
    (ha : a ∈ block L i)
    (gain : ∀ r, virtualPrice v b i x y r r ≤ virtualPrice v b i x y r (σ r))
    (src : ∀ r ∈ block L i, virtualPrice v b i x y r a ≤ virtualPrice v b i x y r (σ r))
    (choice : value v (σ.symm i) {b i,y} ≤ value v (σ.symm i) {b i,x}) :
    Service v p False C (block L i) (stock L P seed i ∪ {f i,x,y}) 1 := by
  have hxC := (mem_sdiff.mp hx).1
  have hyC := (mem_sdiff.mp hy).1
  have hi' := s.member hi
  have hbi := s.seats.marked i hi
  have hneq (g : G) (hg : g ∈ C \ P.image f) (k : I) (hk : k ∈ block L i) : b k ≠ g := by
    by_cases h : k = i
    · subst k
      rw [hbi]
      exact fun he => (mem_sdiff.mp hg).2 (he ▸ mem_image_of_mem _ hi)
    exact fun he => (s.seats.pure k (s.barrier hi hk h)).1 (he.symm ▸ (mem_sdiff.mp hg).1)
  let W (r : I) := slot b i a x y (σ r)
  have hb (r : I) : virtualPrice v b i x y r (σ r) ≤ value v r (W r) := by
    apply slot_value s.nn
    intro he
    rwa [show r = σ.symm i from (σ.eq_symm_apply).mpr he]
  have hp (r : I) (hr : r ∈ block L i) : p r ≤ value v r (W r) := by
    apply (inner r hr).trans
    apply le_trans _ ((gain r).trans (hb r))
    by_cases he : r = i
    · subst r
      rw [virtualPrice,ite_eq_left rfl,hbi]
      exact le_max_of_le_left (single_le_sum (fun g _ => s.nn i g) (mem_insert_self _ _))
    rw [virtualPrice,ite_eq_right he]
    exact s.seats.payment r _ (s.mark r)
  have hfull := slot_labels (b := b) (x := x) (y := y) hi' ha σ hm
  rw [(s.original hi).supply,hbi] at hfull
  refine ⟨W,hfull,?_,hp,?_,fun hn => False.elim hn⟩
  · intro j hj k hk g hg hg'
    exact σ.injective (slot_unique s.seats.distinct (hneq _ hx) (hneq _ hy) hne
      ((hm _).mpr hj) ((hm _).mpr hk) hg hg')
  intro r j _ g hg
  let q (t : I) := if t ∈ block L i then value v t (W t) else p t
  have hpq : p r ≤ q r := by
    unfold q
    split
    · exact hp _ ‹_›
    exact le_rfl
  have hmixed (he : a = i) :
      value v r {b i,x} ≤ q r ∧ value v r {b i,y} ≤ q r := by
    by_cases hr : r ∈ block L i
    · have h := (src r hr).trans (hb r)
      rw [he,virtualPrice,ite_eq_left rfl] at h
      simp only [q,ite_eq_left hr]
      exact max_le_iff.mp h
    rw [hbi]
    have h := outer r (by_contra fun hn => hr (mem_compl.mpr hn))
    exact ⟨h.1.trans hpq,h.2.trans hpq⟩
  have hsrc : v r (b a) ≤ q r := by
    by_cases he : a = i
    · rw [he,hbi]
      exact (floor r _ (s.mark i)).trans hpq
    by_cases hr : r ∈ block L i
    · have h := (src r hr).trans (hb r)
      rw [virtualPrice,ite_eq_right he] at h
      simpa only [q,ite_eq_left hr] using h
    have hba := s.seats.pure _ (s.barrier hi ha he)
    obtain ⟨z,hz,hgt⟩ := (s.loc _ hi).reject s.paid (mem_compl.mp ha)
      (by rw [hba.2]; exact mem_singleton_self _) hba.1
      (show r ∈ L i from by_contra fun hn => hr (mem_compl.mpr hn))
    exact hgt.le.trans ((floor r _ hz).trans hpq)
  have hmark : v r (b i) ≤ q r := by
    rw [hbi]; exact (floor r _ (s.mark _)).trans hpq
  exact slot_head (p := q) s.nn ((floor r _ hxC).trans hpq) ((floor r _ hyC).trans hpq)
    hmark hsrc (fun he => ⟨(hmixed he).1,(hmixed he).2,(pad _).trans hpq⟩) (σ j) g hg

theorem Scene.one_ticket (s : Scene v C P f seed b L E) (hi : i ∈ P)
    (hx : x ∈ C \ P.image f) (hy : y ∈ C \ P.image f) (hne : x ≠ y)
    (floor : ∀ r g, g ∈ C → v r g ≤ p r)
    (inner : ∀ r ∈ block L i, p r ≤ v r (f r))
    (pad : ∀ r, value v r {x,y} ≤ p r)
    (outer : ∀ r ∈ L i, value v r {f i,x} ≤ p r ∧ value v r {f i,y} ≤ p r) :
    Service v p False C (block L i) (stock L P seed i ∪ {f i,x,y}) 1 := by
  obtain ⟨σ,hfix,hgain,a,ha,hsrc⟩ := Exterior.exists_source_perm
    (block L i) ⟨i,s.member hi⟩ (virtualPrice v b i x y)
  have hm (k : I) : σ k ∈ block L i ↔ k ∈ block L i := by
    constructor
    · intro h
      by_contra hn
      rw [hfix _ hn] at h
      exact hn h
    intro h
    by_contra hn
    have he : σ k = k := σ.injective (hfix _ hn)
    exact hn (he.symm ▸ h)
  rcases le_total (value v (σ.symm i) {b i,y}) (value v (σ.symm i) {b i,x}) with h|h
  · exact s.one_ticket_ordered hi hx hy hne floor inner pad outer σ hm ha hgain hsrc h
  have hsw : virtualPrice v b i x y = virtualPrice v b i y x := by
    funext r j
    unfold virtualPrice; rw [max_comm]
  rw [hsw] at hgain hsrc
  have hp : ∀ r, value v r {y,x} ≤ p r := by rw [pair_comm y x]; exact pad
  have ht := s.one_ticket_ordered hi hy hx hne.symm floor inner hp
    (fun r hr => (outer _ hr).symm) σ hm ha hgain hsrc h
  rwa [pair_comm y x] at ht

end EFXNPlusFive.ThreeTop
