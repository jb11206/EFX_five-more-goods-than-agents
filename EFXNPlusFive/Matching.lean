import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Finite matching tools for the paid-pair reduction

A matching is an actual injection on labelled rows. We use cardinal inequalities
instead of truncated natural-number deficiencies, including on the empty set.
-/

namespace EFXNPlusFive.Matching

open Finset

variable {I G : Type*}

/-- The eligible labels of every selected row admit distinct representatives. -/
def MatchOn (N : I → Finset G) (X : Finset I) : Prop :=
  ∃ f : ↥X → G, Function.Injective f ∧ ∀ i : ↥X, f i ∈ N i.1

/-- A matching of all selected rows whose image is exactly the prescribed packet set. -/
def Seats [DecidableEq G] (N : I → Finset G) (X : Finset I) (P : Finset G) : Prop :=
  ∃ f : ↥X → G, Function.Injective f ∧ (∀ i : ↥X, f i ∈ N i.1) ∧ X.attach.image f = P

/-- A subset of rows supports a matching of cardinality k. -/
def HasSize (N : I → Finset G) (X : Finset I) (k : ℕ) : Prop :=
  ∃ Y ⊆ X, Y.card = k ∧ MatchOn N Y

/-- Exact matching rank: the lower bound has a witness, not just a count. -/
def HasRank (N : I → Finset G) (X : Finset I) (k : ℕ) : Prop :=
  HasSize N X k ∧ ∀ Y ⊆ X, MatchOn N Y → Y.card ≤ k

section Hall

variable [DecidableEq G] {N : I → Finset G} {X Y : Finset I} {P : Finset G}

def HallOn (N : I → Finset G) (X : Finset I) : Prop :=
  ∀ Y ⊆ X, Y.card ≤ (Y.biUnion N).card

theorem Seats.matchOn (h : Seats N X P) : MatchOn N X := by
  obtain ⟨f,hf,he,_⟩ := h
  exact ⟨f,hf,he⟩

theorem Seats.card_eq (h : Seats N X P) : X.card = P.card := by
  obtain ⟨f,hf,_,rfl⟩ := h
  rw [card_image_of_injective _ hf, card_attach]

theorem MatchOn.card_le (h : MatchOn N X) : X.card ≤ (X.biUnion N).card := by
  obtain ⟨f,hf,he⟩ := h
  have hs : X.attach.image f ⊆ X.biUnion N := by
    intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact mem_biUnion.mpr ⟨i.1,i.2,he i⟩
  simpa only [card_image_of_injective _ hf, card_attach] using card_le_card hs

omit [DecidableEq G] in
theorem MatchOn.mono (h : MatchOn N X) (hYX : Y ⊆ X) : MatchOn N Y := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨fun i => f ⟨i.1,hYX i.2⟩, fun i j hij =>
    Subtype.ext (congrArg (fun z : ↥X => z.1) (hf hij)), fun _ => he _⟩

theorem MatchOn.hall (h : MatchOn N X) : HallOn N X :=
  fun _ hY => (h.mono hY).card_le

theorem hall_iff_matchOn (N : I → Finset G) (X : Finset I) : HallOn N X ↔ MatchOn N X := by
  classical
  refine ⟨fun h => ?_, MatchOn.hall⟩
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i : ↥X => N i)).mp
  intro Y
  have hs : Y.image Subtype.val ⊆ X := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.2
  have hu : (Y.image Subtype.val).biUnion N = Y.biUnion (fun i : ↥X => N i) := by
    ext g
    simp
  have hh := h _ hs
  rwa [card_image_of_injective _ Subtype.val_injective, hu] at hh

theorem matchOn_or_violation (N : I → Finset G) (X : Finset I) :
    MatchOn N X ∨ ∃ Y ⊆ X, (Y.biUnion N).card < Y.card := by
  by_cases h : HallOn N X
  · exact Or.inl ((hall_iff_matchOn N X).mp h)
  right
  by_contra h'
  exact h fun Y hY => le_of_not_gt (fun hbad => h' ⟨Y,hY,hbad⟩)

/-- Reverse the incidence relation, restricting rows to X. -/
def buyers (N : I → Finset G) (X : Finset I) (g : G) : Finset I :=
  X.filter fun i => g ∈ N i

@[simp] theorem mem_buyers (N : I → Finset G) (X : Finset I) (g : G) (i : I) :
    i ∈ buyers N X g ↔ i ∈ X ∧ g ∈ N i := by simp [buyers]

/-- Dual Hall bound. If d is the number of vacancies and no row set loses
more than d representatives, every designated packet can be seated. -/
theorem hall_buyers [DecidableEq I] {d : ℕ}
    (hs : X.biUnion N ⊆ P) (hc : X.card = P.card + d)
    (h : ∀ Y ⊆ X, Y.card ≤ (Y.biUnion N).card + d) :
    HallOn (buyers N X) P := by
  intro Q hQ
  let R := Q.biUnion (buyers N X)
  have hr : R ⊆ X := by
    intro i hi
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp hi
    exact (mem_buyers _ _ _ _).mp hg |>.1
  have hx : (X \ R).biUnion N ⊆ P \ Q := by
    intro g hg
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hg
    obtain ⟨him,hout⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨hs (mem_biUnion.mpr ⟨i,him,he⟩),fun hgQ => ?_⟩
    exact hout (mem_biUnion.mpr ⟨g,hgQ,(mem_buyers _ _ _ _).mpr ⟨him,he⟩⟩)
  have h1 := h (X \ R) sdiff_subset
  have h2 := card_le_card hx
  have h3 := card_sdiff_add_card_eq_card hr
  have h4 := card_sdiff_add_card_eq_card hQ
  change Q.card ≤ R.card
  omega

/-- Turn a matching of packet owners into a matching of rows with the same
physical labels. This covers the empty packet set without a default label. -/
theorem seats_of_buyers (h : MatchOn (buyers N X) P) :
    ∃ M ⊆ X, Seats N M P := by
  classical
  obtain ⟨f,hf,he⟩ := h
  let M := P.attach.image f
  have hM : M ⊆ X := by
    intro i hi
    obtain ⟨g,_,rfl⟩ := mem_image.mp hi
    exact ((mem_buyers _ _ _ _).mp (he g)).1
  let g : ↥P → ↥M := fun p => ⟨f p,mem_image_of_mem _ (mem_attach P p)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      exact hf (congrArg Subtype.val hij)
    · intro i
      obtain ⟨p,_,hp⟩ := mem_image.mp i.2
      exact ⟨p,Subtype.ext hp⟩
  let e := Equiv.ofBijective g hg
  refine ⟨M,hM,fun i => (e.symm i).1,
    fun i j h => e.symm.injective (Subtype.ext h),?_,?_⟩
  · intro i
    have heq : f (e.symm i) = i.1 := congrArg Subtype.val (e.apply_symm_apply i)
    have hp := ((mem_buyers _ _ _ _).mp (he (e.symm i))).2
    rwa [heq] at hp
  · ext p
    constructor
    · intro hi
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact (e.symm i).2
    · intro hp
      refine mem_image.mpr ⟨e ⟨p,hp⟩, mem_attach _ _, ?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply ⟨p,hp⟩)

/-- Saturate a right set of size |X|-d, with exactly d explicit vacant rows. -/
theorem seats_of_defect [DecidableEq I] {d : ℕ}
    (hs : X.biUnion N ⊆ P) (hc : X.card = P.card + d)
    (h : ∀ Y ⊆ X, Y.card ≤ (Y.biUnion N).card + d) :
    ∃ V ⊆ X, V.card = d ∧ Seats N (X \ V) P := by
  obtain ⟨M,hM,hseat⟩ := seats_of_buyers
    ((hall_iff_matchOn _ _).mp (hall_buyers hs hc h))
  refine ⟨X \ M, sdiff_subset, ?_, ?_⟩
  · have := hseat.card_eq
    have := card_sdiff_add_card_eq_card hM
    omega
  · rwa [Finset.sdiff_sdiff_eq_self hM]

theorem rank_of_defect {d : ℕ}
    (hs : X.biUnion N ⊆ P) (hc : X.card = P.card + d)
    (h : ∀ Y ⊆ X, Y.card ≤ (Y.biUnion N).card + d) :
    HasRank N X P.card := by
  classical
  obtain ⟨V,hV,_,hseat⟩ := seats_of_defect hs hc h
  refine ⟨⟨X \ V,sdiff_subset,hseat.card_eq,hseat.matchOn⟩,?_⟩
  intro Y hY hm
  exact hm.card_le.trans (card_le_card ((biUnion_subset_biUnion_of_subset_left N hY).trans hs))

theorem seats_one_vacant [DecidableEq I]
    (hs : X.biUnion N ⊆ P) (hc : X.card = P.card + 1)
    (h : ∀ Y ⊆ X, Y.card ≤ (Y.biUnion N).card + 1) :
    ∃ r ∈ X, Seats N (X.erase r) P := by
  obtain ⟨V,hV,hcV,hseat⟩ := seats_of_defect hs hc h
  obtain ⟨r,rfl⟩ := card_eq_one.mp hcV
  exact ⟨r,hV (mem_singleton_self r),by rwa [erase_eq]⟩

end Hall

section Vacancy

variable [DecidableEq G] {N : I → Finset G} {X Y : Finset I} {P : Finset G}

theorem Seats.packets_subset (h : Seats N X P) : P ⊆ X.biUnion N := by
  obtain ⟨f,_,he,rfl⟩ := h
  intro g hg
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  exact mem_biUnion.mpr ⟨i.1,i.2,he i⟩

theorem Seats.restrict (h : Seats N X P) (hy : Y ⊆ X) :
    ∃ Q ⊆ P, Seats N Y Q := by
  obtain ⟨f,hf,he,rfl⟩ := h
  let e : ↥Y → ↥X := fun i => ⟨i.1,hy i.2⟩
  refine ⟨Y.attach.image (fun i => f (e i)),?_,fun i => f (e i),?_,fun i => he _,rfl⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact mem_image_of_mem _ (mem_attach _ _)
  · intro i j hij
    exact Subtype.ext (congrArg (fun i : ↥X => i.1) (hf hij))

theorem MatchOn.seats (h : MatchOn N X) (hp : X.biUnion N ⊆ P)
    (hc : X.card = P.card) : Seats N X P := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,he,eq_of_subset_of_card_le ?_ ?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact hp (mem_biUnion.mpr ⟨i.1,i.2,he i⟩)
  · rw [card_image_of_injective _ hf, card_attach, hc]

theorem seats_of_restricted_hall (hc : X.card = P.card)
    (h : ∀ Y ⊆ X, Y.card ≤ (Y.biUnion N ∩ P).card) : Seats N X P := by
  let N' := fun i => N i ∩ P
  have hh : HallOn N' X := by
    intro Y hY
    simpa only [biUnion_inter, N'] using h Y hY
  have hs : X.biUnion N' ⊆ P := by
    intro g hg
    obtain ⟨i,_,hig⟩ := mem_biUnion.mp hg
    exact (mem_inter.mp hig).2
  obtain ⟨f,hf,he,hr⟩ := ((hall_iff_matchOn _ _).mp hh).seats hs hc
  exact ⟨f,hf,fun i => (mem_inter.mp (he i)).1,hr⟩

/-- Neighbourhood cardinalities are submodular. No truncation of the
corresponding deficiencies is needed. -/
theorem neighbour_submodular [DecidableEq I] (N : I → Finset G) (X Y : Finset I) :
    ((X ∪ Y).biUnion N).card + ((X ∩ Y).biUnion N).card ≤
      (X.biUnion N).card + (Y.biUnion N).card := by
  have hs : (X ∩ Y).biUnion N ⊆ X.biUnion N ∩ Y.biUnion N :=
    subset_inter (biUnion_subset_biUnion_of_subset_left N inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left N inter_subset_right)
  rw [union_biUnion, ← card_union_add_card_inter (X.biUnion N) (Y.biUnion N)]
  exact Nat.add_le_add_left (card_le_card hs) _

/-- If the packet w and row s are vacant, a failed full matching yields
a tight side Z missing w. On the exterior *any* chosen packet can be
released. This is the Hall form of the alternating-path vacancy search. -/
theorem vacancy_cut [DecidableEq I] {s : I} {w : G}
    (hs : s ∈ X) (hw : w ∈ P) (hsub : X.biUnion N ⊆ P)
    (hpartial : Seats N (X.erase s) (P.erase w)) (hfail : ¬ Seats N X P) :
    ∃ Z ⊆ X, s ∈ Z ∧ w ∉ Z.biUnion N ∧
      (Z.biUnion N).card + 1 = Z.card ∧ Seats N (Z.erase s) (Z.biUnion N) ∧
      ∀ g ∈ P \ Z.biUnion N, Seats N (X \ Z) ((P \ Z.biUnion N).erase g) := by
  classical
  have hc : X.card = P.card := by
    have h1 := hpartial.card_eq
    have h2 := card_erase_add_one hs
    have h3 := card_erase_add_one hw
    omega
  have hviol : ∃ Z ⊆ X, (Z.biUnion N).card < Z.card := by
    rcases matchOn_or_violation N X with h | h
    · exact (hfail (h.seats hsub hc)).elim
    · exact h
  let bad := X.powerset.filter fun Z => (Z.biUnion N).card < Z.card
  have hb : bad.Nonempty := by
    obtain ⟨Z,hZ,hcZ⟩ := hviol
    exact ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr hZ,hcZ⟩⟩
  obtain ⟨Z,hZ,hmax⟩ := exists_max_image bad Finset.card hb
  obtain ⟨hz,hd⟩ := mem_filter.mp hZ
  have hzX := mem_powerset.mp hz
  have hsz : s ∈ Z := by
    by_contra h
    exact (not_lt_of_ge (hpartial.matchOn.hall _ (subset_erase.mpr ⟨hzX,h⟩))) hd
  obtain ⟨Q,hQ,hseat⟩ := hpartial.restrict (erase_subset_erase s hzX)
  have hqN : Q ⊆ Z.biUnion N := hseat.packets_subset.trans
    (biUnion_subset_biUnion_of_subset_left N (erase_subset s Z))
  have hq := hseat.card_eq
  have he := card_erase_add_one hsz
  have heq : Q = Z.biUnion N := eq_of_subset_of_card_le hqN (by omega)
  subst Q
  have hdc : (Z.biUnion N).card + 1 = Z.card := by omega
  obtain ⟨hzP,hwz⟩ := subset_erase.mp hQ
  refine ⟨Z,hzX,hsz,hwz,hdc,hseat,?_⟩
  intro g hg
  apply seats_of_restricted_hall
  · have h1 := card_sdiff_add_card_eq_card hzX
    have h2 := card_sdiff_add_card_eq_card hzP
    have h3 := card_erase_add_one hg
    omega
  intro Y hY
  by_cases hye : Y = ∅
  · simp [hye]
  have hdis : Disjoint Z Y := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp (hY hj)).2 hi
  have hyX : Y ⊆ X := hY.trans sdiff_subset
  have hcard : (Z ∪ Y).card ≤ ((Z ∪ Y).biUnion N).card := by
    by_contra! h
    have hmax' := hmax (Z ∪ Y) (mem_filter.mpr
      ⟨mem_powerset.mpr (union_subset hzX hyX),h⟩)
    rw [card_union_of_disjoint hdis] at hmax'
    have hypos := card_pos.mpr (nonempty_iff_ne_empty.mpr hye)
    omega
  rw [card_union_of_disjoint hdis, union_biUnion] at hcard
  have hid : Z.biUnion N ∪ Y.biUnion N =
      Z.biUnion N ∪ (Y.biUnion N \ Z.biUnion N) := by
    ext a
    simp only [mem_union, mem_sdiff]
    tauto
  rw [hid] at hcard
  have hupper := card_union_le (Z.biUnion N) (Y.biUnion N \ Z.biUnion N)
  have hh : (Y.biUnion N \ Z.biUnion N).erase g ⊆
      Y.biUnion N ∩ (P \ Z.biUnion N).erase g := by
    intro a ha
    obtain ⟨hag,ha'⟩ := mem_erase.mp ha
    obtain ⟨hya,hza⟩ := mem_sdiff.mp ha'
    exact mem_inter.mpr ⟨hya,mem_erase.mpr ⟨hag,mem_sdiff.mpr
      ⟨hsub (biUnion_subset_biUnion_of_subset_left N hyX hya),hza⟩⟩⟩
  have hsize := card_le_card hh
  rw [card_erase_eq_ite] at hsize
  split at hsize <;> omega

end Vacancy

section Extend

variable [DecidableEq I] [DecidableEq G]
  {N : I → Finset G} {X Y : Finset I} {P Q : Finset G}

omit [DecidableEq I] in
theorem Seats.buyers_match (h : Seats N Y P) (hy : Y ⊆ X) : MatchOn (buyers N X) P := by
  obtain ⟨f,_,he,himg⟩ := h
  have hpre (g : ↥P) : ∃ i : ↥Y, f i = g.1 := by
    have hg : g.1 ∈ Y.attach.image f := by rw [himg]; exact g.2
    obtain ⟨i,_,hi⟩ := mem_image.mp hg
    exact ⟨i,hi⟩
  choose a ha using hpre
  refine ⟨fun g => (a g).1,?_,?_⟩
  · intro g g' hgg
    have hi : a g = a g' := Subtype.ext hgg
    exact Subtype.ext ((ha g).symm.trans ((congrArg f hi).trans (ha g')))
  · intro g
    refine (mem_buyers _ _ _ _).mpr ⟨hy (a g).2,?_⟩
    rw [← ha g]
    exact he _

/-- A matched label family extends by a fresh label whenever the whole
row set can be matched and there are vacant rows. The proof uses a largest
tight Hall subset; it never requires a default packet or row. -/
theorem MatchOn.add_label (hfull : MatchOn N X) (h : MatchOn (buyers N X) P)
    (hlt : P.card < X.card) :
    ∃ g ∈ X.biUnion N, g ∉ P ∧ MatchOn (buyers N X) (insert g P) := by
  classical
  let B := buyers N X
  let tight := P.powerset.filter fun T => (T.biUnion B).card = T.card
  have hne : tight.Nonempty := ⟨∅,by simp [tight]⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image tight Finset.card hne
  obtain ⟨hTp,hTc⟩ := mem_filter.mp hT
  have hTP := mem_powerset.mp hTp
  have hgrow (U : Finset G) (hu : U ⊆ P) (huc : (U.biUnion B).card = U.card) :
      U ⊆ T := by
    have un := union_subset hTP hu
    have hh1 : (T ∪ U).card ≤ ((T ∪ U).biUnion B).card := h.hall _ un
    have hh2 : (T ∩ U).card ≤ ((T ∩ U).biUnion B).card :=
      h.hall _ (inter_subset_left.trans hTP)
    have hsm := neighbour_submodular B T U
    have hcard := card_union_add_card_inter T U
    have hut : T ∪ U ∈ tight := mem_filter.mpr ⟨mem_powerset.mpr un,by omega⟩
    have heq := eq_of_subset_of_card_le subset_union_left (hmax _ hut)
    exact (show U ⊆ T ∪ U from subset_union_right).trans (le_of_eq heq.symm)
  have hBx : T.biUnion B ⊆ X := by
    intro i hi
    obtain ⟨g,_,hig⟩ := mem_biUnion.mp hi
    exact ((mem_buyers _ _ _ _).mp hig).1
  have hnew : ∃ g ∈ (X \ T.biUnion B).biUnion N, g ∉ P := by
    by_contra hnone
    have hsub : (X \ T.biUnion B).biUnion N ⊆ P \ T := by
      intro g hg
      refine mem_sdiff.mpr ⟨by_contra (fun hgp => hnone ⟨g,hg,hgp⟩),?_⟩
      intro hgt
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp hg
      obtain ⟨hiX,hout⟩ := mem_sdiff.mp hi
      exact hout (mem_biUnion.mpr ⟨g,hgt,(mem_buyers _ _ _ _).mpr ⟨hiX,he⟩⟩)
    have h1 := hfull.hall (X \ T.biUnion B) sdiff_subset
    have h2 := card_le_card hsub
    have h3 := card_sdiff_add_card_eq_card hBx
    have h4 := card_sdiff_add_card_eq_card hTP
    omega
  obtain ⟨g,hg,hgp⟩ := hnew
  refine ⟨g,biUnion_subset_biUnion_of_subset_left N sdiff_subset hg,hgp,
    (hall_iff_matchOn _ _).mp ?_⟩
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hg
  obtain ⟨hiX,hout⟩ := mem_sdiff.mp hi
  intro U hu
  by_cases hgu : g ∈ U
  · have hup : U.erase g ⊆ P := by
      intro a ha
      obtain ⟨hag,hau⟩ := mem_erase.mp ha
      exact (mem_insert.mp (hu hau)).resolve_left hag
    have huc : (U.erase g).card ≤ ((U.erase g).biUnion B).card := h.hall _ hup
    have hun := biUnion_subset_biUnion_of_subset_left B (erase_subset g U)
    have hec := card_erase_add_one hgu
    change U.card ≤ (U.biUnion B).card
    rcases huc.eq_or_lt with heq | hlt'
    · have hut := hgrow _ hup heq.symm
      have hii : i ∈ U.biUnion B :=
        mem_biUnion.mpr ⟨g,hgu,(mem_buyers _ _ _ _).mpr ⟨hiX,he⟩⟩
      have hiout : i ∉ (U.erase g).biUnion B :=
        fun hmem => hout (biUnion_subset_biUnion_of_subset_left B hut hmem)
      have hcard := card_lt_card ((ssubset_iff_of_subset hun).mpr ⟨i,hii,hiout⟩)
      omega
    · have := card_le_card hun
      omega
  · apply h.hall
    intro a ha
    exact (mem_insert.mp (hu ha)).resolve_left (by rintro rfl; contradiction)

/-- Retain every already seated right label while matching all rows.
This is the augmentation used for pure labels plus new individual tops. -/
theorem MatchOn.extend_seats (hfull : MatchOn N X) (h : Seats N Y P) (hy : Y ⊆ X) :
    ∃ Q, P ⊆ Q ∧ Seats N X Q := by
  classical
  let choices := (X.biUnion N).powerset.filter fun Q =>
    P ⊆ Q ∧ MatchOn (buyers N X) Q
  have hP : P ∈ choices := mem_filter.mpr
    ⟨mem_powerset.mpr (h.packets_subset.trans
      (biUnion_subset_biUnion_of_subset_left N hy)),Subset.refl _,h.buyers_match hy⟩
  obtain ⟨Q,hQ,hmax⟩ := exists_max_image choices Finset.card ⟨P,hP⟩
  obtain ⟨hq,hPQ,hseat⟩ := mem_filter.mp hQ
  obtain ⟨M,hM,hsm⟩ := seats_of_buyers hseat
  have hcard : X.card ≤ Q.card := by
    by_contra! hl
    obtain ⟨g,hg,hout,hadd⟩ := hfull.add_label hseat hl
    have hnew : insert g Q ∈ choices := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hg (mem_powerset.mp hq)),
       hPQ.trans (subset_insert _ _),hadd⟩
    have hc := hmax _ hnew
    rw [card_insert_of_notMem hout] at hc
    omega
  have heq := eq_of_subset_of_card_le hM (hcard.trans_eq hsm.card_eq.symm)
  exact ⟨Q,hPQ,heq ▸ hsm⟩

end Extend

end EFXNPlusFive.Matching
