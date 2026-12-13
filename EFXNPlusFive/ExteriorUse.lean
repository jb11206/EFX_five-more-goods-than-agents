import EFXNPlusFive.Exterior
import EFXNPlusFive.Matching
import EFXNPlusFive.PaidSource

/-!
# Physical two-ticket preplacement for the one-pair exterior principle

The two input matchings have *specified images*.  Their row domains leave
the actual interior pair buyer and exterior triple buyer vacant.  No EFX
allocation, protected selector or near-complete assignment is an input.
-/
namespace EFXNPlusFive.Exterior

open Finset Matching

variable {I G : Type*} [DecidableEq G]

/-- Extend a seated matching to a function on all rows. Its value outside
the matching domain is irrelevant; the vacancy is never given that value. -/
theorem read_seats {N : I → Finset G} {X : Finset I} {A : Finset G}
    (h : Seats N X A) (fallback : G) :
    ∃ f : I → G, (∀ i ∈ X, f i ∈ A ∧ f i ∈ N i) ∧
      (∀ x ∈ A, ∃ i ∈ X, f i = x) ∧
      ∀ i ∈ X, ∀ j ∈ X, f i = f j → i = j := by
  classical
  obtain ⟨s, hs, he, him⟩ := h
  let f (i : I) := if hi : i ∈ X then s ⟨i, hi⟩ else fallback
  have hf (i : I) (hi : i ∈ X) : f i = s ⟨i, hi⟩ := dite_eq_left hi
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi
    rw [hf i hi, ← him]
    exact ⟨mem_image_of_mem _ (mem_attach X _), he _⟩
  · intro x hx
    rw [← him] at hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨i, i.2, hf i i.2⟩
  · intro i hi j hj h
    rw [hf i hi, hf j hj] at h
    exact congrArg Subtype.val (hs h)

variable [Fintype I] [DecidableEq I]

/-- Merge actual matchings on the two blocks, retaining the exterior image
bound even when interior labels are highly priced on the exterior. -/
private theorem merge_seats {N M : I → Finset G} {O : Finset I} {p r : I}
    {A L : Finset G} {v : I → G → ℝ} {F : I → ℝ}
    (hp : p ∉ O) (hr : r ∈ O) (hAL : Disjoint A L)
    (hD : Seats N (Oᶜ.erase p) A) (hO : Seats M (O.erase r) L)
    (hN : ∀ i x, x ∈ N i → F i ≤ v i x)
    (hM : ∀ i x, x ∈ M i → F i ≤ v i x) (fallback : G) :
    ∃ f : I → G,
      (∀ i, i ≠ p → i ≠ r → f i ∈ A ∪ L ∧ F i ≤ v i (f i)) ∧
      (∀ i ∈ O, i ≠ r → f i ∈ L) ∧
      (∀ x ∈ A ∪ L, ∃ i, i ≠ p ∧ i ≠ r ∧ f i = x) ∧
      ∀ i j, i ≠ p → i ≠ r → j ≠ p → j ≠ r → f i = f j → i = j := by
  obtain ⟨d, hd, dc, di⟩ := read_seats hD fallback
  obtain ⟨o, ho, oc, oi⟩ := read_seats hO fallback
  let f (i : I) := if i ∈ O then o i else d i
  have df (i : I) (hi : i ∉ O) : f i = d i := ite_eq_right hi
  have of' (i : I) (hi : i ∈ O) : f i = o i := ite_eq_left hi
  have md (i : I) (hip : i ≠ p) (hi : i ∉ O) : i ∈ Oᶜ.erase p :=
    mem_erase.mpr ⟨hip, mem_compl.mpr hi⟩
  have mo (i : I) (hir : i ≠ r) (hi : i ∈ O) : i ∈ O.erase r :=
    mem_erase.mpr ⟨hir, hi⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i hip hir
    by_cases hi : i ∈ O
    · rw [of' i hi]
      have H := ho i (mo i hir hi)
      exact ⟨mem_union_right _ H.1, hM _ _ H.2⟩
    · rw [df i hi]
      have H := hd i (md i hip hi)
      exact ⟨mem_union_left _ H.1, hN _ _ H.2⟩
  · intro i hi hir
    rw [of' i hi]
    exact (ho i (mo i hir hi)).1
  · intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i, hi, he⟩ := dc x h
      obtain ⟨hip, hi'⟩ := mem_erase.mp hi
      have hn := mem_compl.mp hi'
      exact ⟨i, hip, fun e => hn (e.symm ▸ hr), (df i hn).trans he⟩
    · obtain ⟨i, hi, he⟩ := oc x h
      obtain ⟨hir, hi'⟩ := mem_erase.mp hi
      exact ⟨i, fun e => hp (e ▸ hi'), hir, (of' i hi').trans he⟩
  · intro i j hip hir hjp hjr hij
    by_cases hi : i ∈ O <;> by_cases hj : j ∈ O
    · rw [of' i hi, of' j hj] at hij
      exact oi _ (mo i hir hi) _ (mo j hjr hj) hij
    · rw [of' i hi, df j hj] at hij
      exact (disjoint_left.mp hAL (hd j (md j hjp hj)).1
        (hij ▸ (ho i (mo i hir hi)).1)).elim
    · rw [df i hi, of' j hj] at hij
      exact (disjoint_left.mp hAL (hd i (md i hip hi)).1
        (hij.symm ▸ (ho j (mo j hjr hj)).1)).elim
    · rw [df i hi, df j hj] at hij
      exact di _ (md i hip hi) _ (md j hjp hj) hij

omit [Fintype I] [DecidableEq I] in
theorem pair_head (v : I → G → ℝ) (F : I → ℝ) (E : Finset G)
    (hE : E.card = 2) (i : I) (h : ∀ x ∈ E, v i x ≤ F i)
    (z : G) (hz : z ∈ E) : value v i (E.erase z) ≤ F i := by
  have hc : (E.erase z).card = 1 := by rw [card_erase_of_mem hz, hE]
  obtain ⟨x, hx⟩ := card_eq_one.mp hc
  have hxE : x ∈ E := (mem_erase.mp (show x ∈ E.erase z by rw [hx]; simp)).2
  rw [hx]
  simpa only [value, sum_singleton] using h x hxE

/-- A designated ticket receives exactly one physical spare pad. -/
def ticket (h g a b x : G) : Finset G :=
  if x = h then {h, a} else if x = g then {g, b} else {x}

theorem mem_ticket {h g a b x z : G} (hhg : h ≠ g) :
    z ∈ ticket h g a b x ↔ z = x ∨ (x = h ∧ z = a) ∨ (x = g ∧ z = b) := by
  by_cases hx : x = h
  · subst x
    simp [ticket, hhg]
  by_cases hx' : x = g
  · subst x
    simp [ticket, hx]
  simp [ticket, hx, hx']

omit [Fintype I] [DecidableEq I] in
theorem ticket_head (v : I → G → ℝ) (F : I → ℝ) (i : I) (h g a b x z : G)
    (hha : h ≠ a) (hgb : g ≠ b)
    (hF : 0 ≤ F i) (hh : v i h ≤ F i) (hg : v i g ≤ F i)
    (ha : v i a ≤ F i) (hb : v i b ≤ F i) (hz : z ∈ ticket h g a b x) :
    value v i ((ticket h g a b x).erase z) ≤ F i := by
  by_cases hxh : x = h
  · simp only [ticket, ite_eq_left hxh] at hz ⊢
    apply pair_head v F _ (card_pair hha) i _ z hz
    intro y hy
    rcases mem_insert.mp hy with rfl|h'
    · exact hh
    · rwa [mem_singleton.mp h']
  by_cases hxg : x = g
  · simp only [ticket, ite_eq_right hxh, ite_eq_left hxg] at hz ⊢
    apply pair_head v F _ (card_pair hgb) i _ z hz
    intro y hy
    rcases mem_insert.mp hy with rfl|h'
    · exact hg
    · rwa [mem_singleton.mp h']
  simp only [ticket, ite_eq_right hxh, ite_eq_right hxg] at hz ⊢
  rw [mem_singleton.mp hz, erase_singleton]
  simpa only [value, sum_empty] using hF

/-- Extract the unique physical item missing from a funded head. -/
private theorem head_witness {T E : Finset G} (hT : T.card = 3)
    (he : E ⊆ T) (hE : E.card = 2) : ∃ z ∈ T, T.erase z = E := by
  have hc : (T \ E).card = 1 := by rw [card_sdiff_of_subset he, hT, hE]
  obtain ⟨z, hz⟩ := card_eq_one.mp hc
  have h := mem_sdiff.mp (show z ∈ T \ E by rw [hz]; simp)
  refine ⟨z, h.1, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro y hy
    exact mem_erase.mpr ⟨fun e => h.2 (e ▸ hy), he hy⟩
  rw [card_erase_of_mem h.1, hT, hE]

variable [Fintype G]

/-- The actual interface used at the interior/exterior cut. The two
designated active tickets h,g occur in A and hence on the interior. The
seven other active goods U need no ordering and need not have positive
prices. A funded head E of T is tested at the *actual* exterior vacancy. -/
theorem one_pair_of_seats (v : I → G → ℝ) (hpos : ∀ i z, 0 ≤ v i z)
    (F : I → ℝ) (O : Finset I) (p r : I) (hp : p ∉ O) (hr : r ∈ O)
    (A L U : Finset G) (h g : G) (hh : h ∈ A) (hg : g ∈ A) (hhg : h ≠ g)
    (hAL : Disjoint A L) (hcut : Disjoint (A ∪ L) U)
    (hcover : ∀ z, z ∈ A ∪ L ∨ z ∈ U) (hu : U.card = 7)
    (hfloor : ∀ i z, z ∈ U ∨ z = h ∨ z = g → v i z ≤ F i)
    (hcheap : ∀ i ∉ O, ∀ z ∈ L, v i z ≤ F i)
    {N M : I → Finset G}
    (hD : Seats N (Oᶜ.erase p) A) (hO : Seats M (O.erase r) L)
    (hN : ∀ i z, z ∈ N i → F i ≤ v i z)
    (hM : ∀ i z, z ∈ M i → F i ≤ v i z)
    (P T E : Finset G) (hpU : P ⊆ U) (htU : T ⊆ U)
    (hP : P.card = 2) (hT : T.card = 3) (hPT : Disjoint P T)
    (hpayP : F p ≤ value v p P)
    (hET : E ⊆ T) (hE : E.card = 2) (hpayE : F r ≤ value v r E)
    (hheads : ∀ i ∉ O, ∀ Z ⊆ T, Z.card = 2 → value v i Z ≤ F i) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  have hpr : p ≠ r := fun e => hp (e.symm ▸ hr)
  have hu' : P ∪ T ⊆ U := union_subset hpU htU
  have htwo : (U \ (P ∪ T)).card = 2 := by
    rw [card_sdiff_of_subset hu', hu, card_union_of_disjoint hPT, hP, hT]
  obtain ⟨a, b, hab, habs⟩ := card_eq_two.mp htwo
  have ha := mem_sdiff.mp (show a ∈ U \ (P ∪ T) by rw [habs]; simp)
  have hb := mem_sdiff.mp (show b ∈ U \ (P ∪ T) by rw [habs]; simp)
  obtain ⟨f, hf, hfo, fsur, finj⟩ := merge_seats hp hr hAL hD hO hN hM h
  let Q (i : I) := if i = p then P else if i = r then T else ticket h g a b (f i)
  have qp : Q p = P := ite_eq_left rfl
  have qr : Q r = T := by simp [Q, hpr.symm]
  have qt (i : I) (hip : i ≠ p) (hir : i ≠ r) :
      Q i = ticket h g a b (f i) := by simp [Q, hip, hir]
  have hne {x y : G} (hx : x ∈ A ∪ L) (hy : y ∈ U) : x ≠ y :=
    fun e => disjoint_left.mp hcut hx (e.symm ▸ hy)
  have omem (i : I) (hi : i ∈ O) (hir : i ≠ r) : Q i = {f i} := by
    have hx := hfo i hi hir
    have hxh : f i ≠ h := fun e => disjoint_left.mp hAL hh (e ▸ hx)
    have hxg : f i ≠ g := fun e => disjoint_left.mp hAL hg (e ▸ hx)
    rw [qt i (fun e => hp (e ▸ hi)) hir]
    simp [ticket, hxh, hxg]
  have cover (z : G) : ∃ i, z ∈ Q i := by
    rcases hcover z with hz|hz
    · obtain ⟨i, hip, hir, hi⟩ := fsur z hz
      exact ⟨i, by rw [qt i hip hir]; exact (mem_ticket hhg).mpr (Or.inl hi.symm)⟩
    by_cases hzt : z ∈ P ∪ T
    · rcases mem_union.mp hzt with hz'|hz'
      · exact ⟨p, qp.symm ▸ hz'⟩
      · exact ⟨r, qr.symm ▸ hz'⟩
    have hz' : z ∈ ({a,b} : Finset G) := habs ▸ mem_sdiff.mpr ⟨hz, hzt⟩
    rcases mem_insert.mp hz' with hza|hzb
    · obtain ⟨i, hip, hir, hi⟩ := fsur h (mem_union_left _ hh)
      refine ⟨i, ?_⟩
      rw [qt i hip hir]
      exact (mem_ticket hhg).mpr (.inr (.inl ⟨hi, hza⟩))
    · obtain ⟨i, hip, hir, hi⟩ := fsur g (mem_union_left _ hg)
      refine ⟨i, ?_⟩
      rw [qt i hip hir]
      exact (mem_ticket hhg).mpr (.inr (.inr ⟨hi, mem_singleton.mp hzb⟩))
  let parent (z : G) := if z = a then h else if z = b then g else z
  have normal (i : I) (hip : i ≠ p) (hir : i ≠ r) (z : G) (hz : z ∈ Q i) :
      z ∉ P ∪ T ∧ parent z = f i := by
    rw [qt i hip hir] at hz
    rcases (mem_ticket hhg).mp hz with rfl|⟨he, rfl⟩|⟨he, rfl⟩
    · have hx := (hf i hip hir).1
      refine ⟨fun h' => disjoint_left.mp hcut hx (hu' h'), ?_⟩
      simp [parent, hne hx ha.1, hne hx hb.1]
    · exact ⟨ha.2, by simp [parent, he]⟩
    · exact ⟨hb.2, by simp [parent, hab.symm, he]⟩
  have inP (i : I) (z : G) (hz : z ∈ Q i) (hzP : z ∈ P) : i = p := by
    by_contra hip
    by_cases hir : i = r
    · rw [hir, qr] at hz
      exact disjoint_left.mp hPT hzP hz
    exact (normal i hip hir z hz).1 (mem_union_left _ hzP)
  have inT (i : I) (z : G) (hz : z ∈ Q i) (hzT : z ∈ T) : i = r := by
    by_contra hir
    by_cases hip : i = p
    · rw [hip, qp] at hz
      exact disjoint_left.mp hPT hz hzT
    exact (normal i hip hir z hz).1 (mem_union_right _ hzT)
  have uniq (i j : I) (z : G) (hi : z ∈ Q i) (hj : z ∈ Q j) : i = j := by
    by_cases hzp : z ∈ P
    · exact (inP i z hi hzp).trans (inP j z hj hzp).symm
    by_cases hzt : z ∈ T
    · exact (inT i z hi hzt).trans (inT j z hj hzt).symm
    have he (k : I) (hk : z ∈ Q k) : k ≠ p ∧ k ≠ r := by
      constructor
      · intro heq
        rw [heq, qp] at hk
        exact hzp hk
      · intro heq
        rw [heq, qr] at hk
        exact hzt hk
    obtain ⟨hip, hir⟩ := he i hi
    obtain ⟨hjp, hjr⟩ := he j hj
    exact finj i j hip hir hjp hjr
      ((normal i hip hir z hi).2.symm.trans (normal j hjp hjr z hj).2)
  apply one_pair_exterior v hpos F O r hr Q cover uniq
  · rwa [qr]
  · intro j hj hjr
    rw [omem j hj hjr, card_singleton]
  · intro i hir
    by_cases hip : i = p
    · rw [hip, qp]
      exact hpayP
    rw [qt i hip hir]
    exact (hf i hip hir).2.trans (single_le_sum (fun z _ => hpos i z)
      ((mem_ticket hhg).mpr (Or.inl rfl)))
  · obtain ⟨z, hz, hze⟩ := head_witness hT hET hE
    rw [qr]
    exact ⟨z, hz, by rwa [hze]⟩
  · rw [qr]
    exact fun i z hz => hfloor i z (Or.inl (htU hz))
  · intro i j hjr z hz
    by_cases hjp : j = p
    · rw [hjp, qp] at hz ⊢
      exact pair_head v F P hP i (fun y hy => hfloor i y (Or.inl (hpU hy))) z hz
    rw [qt j hjp hjr] at hz ⊢
    have vh := hfloor i h (.inr (.inl rfl))
    exact ticket_head v F i h g a b _ z
      (hne (mem_union_left _ hh) ha.1) (hne (mem_union_left _ hg) hb.1)
      ((hpos _ _).trans vh) vh (hfloor i g (.inr (.inr rfl)))
      (hfloor i a (.inl ha.1)) (hfloor i b (.inl hb.1)) hz
  · intro i hi j hj hjr
    rw [omem j hj hjr]
    simpa only [value, sum_singleton] using hcheap i hi (f j) (hfo j hj hjr)
  · rw [qr]
    intro i hi z hz
    exact hheads i hi (T.erase z) (erase_subset z T) (by rw [card_erase_of_mem hz, hT])


omit [Fintype G] in
/-- Expose any prescribed exterior row by a direct Hall inequality. For
X ⊆ Dᶜ − r, the set D ∪ X is proper; remove the three-unit interior defect
to obtain the exact Hall bound on the exterior labels. -/
theorem exterior_seats_of_proper_defect (N : I → Finset G) (D : Finset I)
    (S : Finset G) (r : I) (hr : r ∉ D)
    (hs : ∀ i, N i ⊆ S) (hcard : S.card + 4 = Fintype.card I)
    (hd : D.card = (D.biUnion N).card + 3)
    (hdef : ∀ Y : Finset I, Y ≠ univ → Y.card ≤ (Y.biUnion N).card + 3) :
    Seats N (Dᶜ.erase r) (S \ D.biUnion N) := by
  have hsub (Y : Finset I) : Y.biUnion N ⊆ S :=
    biUnion_subset_iff_forall_subset.mpr fun i _ => hs i
  apply seats_of_restricted_hall
  · have hL := card_sdiff_add_card_eq_card (hsub D)
    have hdc := card_sdiff_add_card_eq_card (subset_univ D)
    have dc : univ \ D = Dᶜ := by ext; simp
    rw [dc, card_univ] at hdc
    have her := card_erase_add_one (mem_compl.mpr hr)
    omega
  intro X hx
  have hdis : Disjoint D X := by
    apply disjoint_right.mpr
    intro i hi
    exact mem_compl.mp (mem_erase.mp (hx hi)).2
  have hproper : D ∪ X ≠ univ := by
    intro heq
    have hux : r ∈ D ∪ X := heq.symm ▸ mem_univ r
    exact (mem_erase.mp (hx ((mem_union.mp hux).resolve_left hr))).1 rfl
  have hc := hdef _ hproper
  rw [card_union_of_disjoint hdis, union_biUnion] at hc
  have hbound : D.biUnion N ∪ X.biUnion N ⊆
      D.biUnion N ∪ (X.biUnion N ∩ (S \ D.biUnion N)) := by
    intro z hz
    by_cases hd' : z ∈ D.biUnion N
    · exact mem_union_left _ hd'
    have hx' := (mem_union.mp hz).resolve_left hd'
    exact mem_union_right _ (mem_inter.mpr ⟨hx', mem_sdiff.mpr ⟨hsub X hx', hd'⟩⟩)
  have hupper := (card_le_card hbound).trans (card_union_le _ _)
  omega

omit [Fintype I] [Fintype G] in
/-- Minimal Hall failure leaves every designated row free, with the *full*
physical image. The strict defect and proper-subset bounds supply the
one-seat count, not an assumed maximal matching. -/
theorem interior_seats_of_minimal (N : I → Finset G) (D : Finset I)
    (p : I) (hp : p ∈ D) (hbad : (D.biUnion N).card < D.card)
    (hmin : ∀ X ⊂ D, X.card ≤ (X.biUnion N).card) :
    Seats N (D.erase p) (D.biUnion N) := by
  have hall : HallOn N (D.erase p) := by
    intro X hx
    exact hmin X ⟨hx.trans (erase_subset p D),
      fun h => notMem_erase p D (hx (h hp))⟩
  have hmatch := (hall_iff_matchOn _ _).mp hall
  have hsub := biUnion_subset_biUnion_of_subset_left N (erase_subset p D)
  apply hmatch.seats hsub
  have hc := hmatch.card_le.trans (card_le_card hsub)
  have he := card_erase_add_one hp
  omega


/-- The one-pair exit at a minimal two-top cut. The active inventory is
derived from the original paid four-pair map. Neither of the two matchings
nor any choice of pads is an extra premise. The proper-defect bound is
used only in the branch in which no completion has yet been found. -/
theorem one_pair_of_minimal_cut
    {v : I → G → ℝ} {C : Finset G} {P₀ : Finset I} {B : I → Finset G}
    (paid : PaidFour v C P₀ B) (hpos : ∀ i z, 0 ≤ v i z)
    (hex : Fintype.card G = Fintype.card I + 5)
    (F : I → ℝ) (hfloor : ∀ i z, z ∈ C → v i z ≤ F i)
    (h g : G) (hh : h ∈ C) (hg : g ∈ C) (hhg : h ≠ g)
    (hmax : ∀ i, ∃ z ∈ C, F i ≤ v i z)
    (M : I → Finset G)
    (hM : ∀ i z, z ∈ M i → F i ≤ v i z)
    (D : Finset I) (himage : D.biUnion M = D.biUnion (PaidFour.eligible v C) ∪ {h,g})
    (hbad : (D.biUnion M).card < D.card)
    (hmin : ∀ X ⊂ D, X.card ≤ (X.biUnion M).card)
    (P T : Finset G) (hpU : P ⊆ C \ {h,g}) (htU : T ⊆ C \ {h,g})
    (hP : P.card = 2) (hT : T.card = 3) (hPT : Disjoint P T)
    (hsupport : ∃ p ∈ D, F p ≤ value v p P)
    (hwit : ∃ E ⊆ T, E.card = 2 ∧ ∃ r ∉ D, F r ≤ value v r E)
    (hheads : ∀ i ∈ D, ∀ Z ⊆ T, Z.card = 2 → value v i Z ≤ F i) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  classical
  by_contra hfail
  let N := PaidFour.eligible v C
  have hN (i : I) (z : G) : z ∈ N i ↔ z ∉ C ∧ F i ≤ v i z := by
    rw [show N = PaidFour.eligible v C from rfl, PaidFour.mem_eligible]
    constructor
    · rintro ⟨hz, he⟩
      obtain ⟨x, hx, hf⟩ := hmax i
      exact ⟨hz, hf.trans (he x hx)⟩
    · exact fun h' => ⟨h'.1, fun x hx => (hfloor i x hx).trans h'.2⟩
  obtain ⟨p, hp, hpayP⟩ := hsupport
  obtain ⟨E, hET, hE, r, hr, hpayE⟩ := hwit
  let S := univ \ C
  let K := D.biUnion N
  let H := ({h,g} : Finset G)
  let A := K ∪ H
  let L := S \ K
  have hs (i : I) : N i ⊆ S :=
    fun z hz => mem_sdiff.mpr ⟨mem_univ _, ((hN i z).mp hz).1⟩
  have hk : K ⊆ S := biUnion_subset_iff_forall_subset.mpr fun i _ => hs i
  have hh' : h ∈ H := mem_insert_self _ _
  have hg' : g ∈ H := mem_insert_of_mem (mem_singleton_self _)
  have hhc : H ⊆ C := by
    intro z hz
    rcases mem_insert.mp hz with he|he
    · exact he.symm ▸ hh
    · exact (mem_singleton.mp he).symm ▸ hg
  have hkh : Disjoint K H := disjoint_left.mpr fun _ h1 h2 =>
    (mem_sdiff.mp (hk h1)).2 (hhc h2)
  have ha : Seats M (D.erase p) A := by
    have hs' := interior_seats_of_minimal M D p hp hbad hmin
    rw [himage] at hs'
    exact hs'
  have hd : D.card = K.card + 3 := by
    have hc : (D.erase p).card = (K ∪ H).card := ha.card_eq
    have hcH : H.card = 2 := card_pair hhg
    rw [card_union_of_disjoint hkh, hcH] at hc
    have he := card_erase_add_one hp
    omega
  have ho : Seats N (Dᶜ.erase r) L :=
    exterior_seats_of_proper_defect N D S r hr hs paid.card_singletons hd
      (fun Y hy => paid.proper_defect_three hpos hex hfail (D := Y) hy)
  have hAL : Disjoint A L := by
    apply disjoint_left.mpr
    intro z hz hzL
    obtain ⟨hzS, hzK⟩ := mem_sdiff.mp hzL
    exact (mem_sdiff.mp hzS).2 (hhc ((mem_union.mp hz).resolve_left hzK))
  have hu : (C \ H).card = 7 := by
    rw [card_sdiff_of_subset hhc, paid.card_active hex, show H.card = 2 from card_pair hhg]
  have hcut : Disjoint (A ∪ L) (C \ H) := by
    apply disjoint_left.mpr
    intro z hz hzU
    obtain ⟨hzc, hzH⟩ := mem_sdiff.mp hzU
    rcases mem_union.mp hz with hzA|hzL
    · exact (mem_sdiff.mp (hk ((mem_union.mp hzA).resolve_right hzH))).2 hzc
    exact (mem_sdiff.mp (mem_sdiff.mp hzL).1).2 hzc
  have hcover (z : G) : z ∈ A ∪ L ∨ z ∈ C \ H := by
    by_cases hzc : z ∈ C
    · by_cases hzh : z ∈ H
      · exact Or.inl (mem_union_left _ (mem_union_right _ hzh))
      exact Or.inr (mem_sdiff.mpr ⟨hzc,hzh⟩)
    by_cases hzk : z ∈ K
    · exact Or.inl (mem_union_left _ (mem_union_left _ hzk))
    exact Or.inl (mem_union_right _ (mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _, hzc⟩, hzk⟩))
  have hiD (i : I) (hi : i ∉ Dᶜ) : i ∈ D := by simpa using hi
  have hlo (i : I) (hi : i ∉ Dᶜ) (z : G) (hz : z ∈ L) : v i z ≤ F i := by
    obtain ⟨hzS,hzK⟩ := mem_sdiff.mp hz
    exact le_of_not_gt fun hgt => hzK (mem_biUnion.mpr
      ⟨i, hiD i hi, (hN i z).mpr ⟨(mem_sdiff.mp hzS).2, hgt.le⟩⟩)
  have hi : Seats M ((Dᶜ)ᶜ.erase p) A := by rwa [compl_compl]
  apply hfail
  refine one_pair_of_seats v hpos F Dᶜ p r (by simpa using hp) (mem_compl.mpr hr)
    A L (C \ H) h g (mem_union_right _ hh') (mem_union_right _ hg') hhg hAL
    hcut hcover hu ?_ hlo hi ho hM (fun i z hz => ((hN i z).mp hz).2)
    P T E hpU htU hP hT hPT hpayP hET hE hpayE (fun i ho' => hheads i (hiD i ho'))
  intro i z hz
  apply hfloor
  rcases hz with hz|rfl|rfl
  · exact (mem_sdiff.mp hz).1
  · exact hh
  · exact hg

#print axioms one_pair_of_seats
#print axioms exterior_seats_of_proper_defect
#print axioms interior_seats_of_minimal
#print axioms one_pair_of_minimal_cut
end EFXNPlusFive.Exterior

