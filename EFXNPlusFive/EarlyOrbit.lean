import EFXNPlusFive.EarlyReduction

/-!
# The final two incomplete shapes in the early frontier

We need not classify the directed colours of the three-pair triangle.
Giving each source a disjoint ticket and a real buyer yields a finite
rotation directly, with one possible weak buyer d. If d is itself a
source, the separate temporary-map argument below handles its own ticket.
-/
namespace EFXNPlusFive.Early
open Finset

variable {I G : Type*} [DecidableEq G] {v : I → G → ℝ}
    {d : I} {B : I → Finset G}

/-- All actual deletion heads of X at i are paid by Y. -/
def Covers (v : I → G → ℝ) (i : I) (Y X : Finset G) : Prop :=
  ∀ g ∈ X, value v i (X.erase g) ≤ value v i Y

theorem covers_of_whole (hv : ∀ i g, 0 ≤ v i g) {i : I} {Y X : Finset G}
    (h : value v i X ≤ value v i Y) : Covers v i Y X :=
  fun _ _ => (value_mono_of_nonnegative v hv i (erase_subset _ _)).trans h

theorem covers_of_bare (hv : ∀ i g, 0 ≤ v i g) (i : I) (Y : Finset G)
    {X : Finset G} (h : X.card = 1) : Covers v i Y X := by
  intro g hg
  have he : X.erase g = ∅ := card_eq_zero.mp (by have := card_erase_add_one hg; omega)
  simpa [he,value] using value_nonnegative v hv i Y

theorem covers_of_atoms (hv : ∀ i g, 0 ≤ v i g) {i : I} {Y X : Finset G}
    (hc : X.card ≤ 2) (h : ∀ a ∈ X, v i a ≤ value v i Y) : Covers v i Y X := by
  intro g hg
  have := card_erase_add_one hg
  by_cases hz : (X.erase g).card = 0
  · simpa [card_eq_zero.mp hz,value] using value_nonnegative v hv i Y
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (X.erase g).card = 1 by omega)
  have ham : a ∈ X.erase g := by rw [ha]; exact mem_singleton_self _
  simpa [ha,value] using h a (mem_of_mem_erase ham)

omit [DecidableEq G] in
theorem atom_below_whole (hv : ∀ i g, 0 ≤ v i g) {i : I}
    {Y X : Finset G} (h : value v i X ≤ value v i Y) {a : G} (ha : a ∈ X) :
    v i a ≤ value v i Y := by
  simpa [value] using
    (value_mono_of_nonnegative v hv i (singleton_subset_iff.mpr ha)).trans h

/-- A physical ticket can use only its own donor's labels and the free pool. -/
def Local (B : I → Finset G) (j : I) (T : Finset G) : Prop :=
  ∀ a ∈ T, a ∈ B j ∨ ∀ k, a ∉ B k

theorem Local.sep {j k : I} {T : Finset G} (hl : Local B j T)
    (h : Admissible v B) (hne : j ≠ k) : Disjoint T (B k) := by
  apply disjoint_left.mpr
  intro a ha hk
  rcases hl a ha with hj | hf
  · exact hne (h.unique j k a hj hk)
  · exact hf k hk

omit [DecidableEq G] in
theorem Local.old (B : I → Finset G) (j : I) : Local B j (B j) :=
  fun _ hg => Or.inl hg

variable [Fintype I] [Fintype G]

theorem Ticket.locality {j : I} {g : G} {T : Finset G} (ht : Ticket v B j g T)
    (hg : g ∈ free B) : Local B j T := by
  intro a ha
  rcases mem_insert.mp (ht.sub ha) with rfl | hj
  · exact Or.inr (mem_free.mp hg)
  · exact Or.inl hj

theorem Ticket.separate {j k : I} {g g' : G} {T U : Finset G}
    (ht : Ticket v B j g T) (hu : Ticket v B k g' U)
    (h : Admissible v B) (hg : g ∈ free B) (hg' : g' ∈ free B)
    (hne : j ≠ k) (hgg : g ≠ g') : Disjoint T U := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases mem_insert.mp (ht.sub ha) with rfl | hj
  · rcases mem_insert.mp (hu.sub hb) with he | hk
    · exact hgg he
    · exact mem_free.mp hg k hk
  · exact disjoint_left.mp ((hu.locality hg').sep h hne.symm) hb hj

/-- Fix one upstream strict buyer for each bare seat. -/
def Parents (v : I → G → ℝ) (B : I → Finset G) (p : I → I) : Prop :=
  ∀ j ∉ active B, value v (p j) (B (p j)) < value v (p j) (B j)

/-- t is forced into any support containing d and closed under the
chosen upstream links from bare rows. This suffices in place of path lists. -/
def Anchor (B : I → Finset G) (p : I → I) (d t : I) : Prop :=
  ∀ S : Finset I, d ∈ S → (∀ j ∈ S, j ∉ active B → p j ∈ S) → t ∈ S

omit [Fintype G] in
theorem Selected.anchor (h : Selected v d B) (hsrc : sources v B = active B) :
    ∃ p : I → I, Parents v B p ∧ ∃ t ∈ active B, Anchor B p d t := by
  classical
  have hb (j : I) : ∃ i : I, j ∉ active B → value v i (B i) < value v i (B j) := by
    by_cases hj : j ∈ active B
    · exact ⟨j,fun hn => (hn hj).elim⟩
    have hw : Wanted v B (B j) := by
      by_contra hn
      exact hj (hsrc ▸ (mem_sources.mpr hn))
    obtain ⟨i,hi⟩ := hw
    exact ⟨i,fun _ => hi⟩
  choose p hp using hb
  refine ⟨p,hp,?_⟩
  by_contra hn
  let O := univ.filter (Anchor B p d)
  have hno (j) (hj : j ∈ O) : j ∉ active B :=
    fun ha => hn ⟨j,ha,(mem_filter.mp hj).2⟩
  have hne : O.Nonempty := ⟨d,mem_filter.mpr ⟨mem_univ _,fun _ hd _ => hd⟩⟩
  have hstep (j) (hj : j ∈ O) : p j ∈ O :=
    mem_filter.mpr ⟨mem_univ _,fun S hd hS =>
      hS j ((mem_filter.mp hj).2 S hd hS) (hno j hj)⟩
  exact h.no_strict_rotation O hne p B hstep (fun j _ => h.seated j)
    (fun j _ _ hjk _ => (Local.old B j).sep h.toAdmissible hjk)
    (fun j _ k _ hne' => (Local.old B j).sep h.toAdmissible
      (fun he => hne' (congrArg p he)))
    (fun j hj => hp j (hno j hj)) (fun j _ i => h.efx i j)

/-- A simultaneous set of offers to active seats. Only d can receive a
non-improving ticket. It must then pay each new head and every retained
old head, except at the forced anchor t and d itself. -/
structure Proposal (v : I → G → ℝ) (B : I → Finset G) (d t : I)
    (P : I → Finset G) (b : I → I) : Prop where
  ne : ∀ j ∈ active B, (P j).Nonempty
  localTicket : ∀ j ∈ active B, Local B j (P j)
  pairwise : ∀ j ∈ active B, ∀ k ∈ active B, b j ≠ b k → Disjoint (P j) (P k)
  guard : ∀ j ∈ active B, Guarded v B (P j)
  buyer : ∀ j ∈ active B, value v (b j) (B (b j)) < value v (b j) (P j) ∨
    (b j = d ∧ j ≠ d ∧ ((b t = d → j = t) → (∀ k ∈ active B, Covers v d (P j) (P k)) ∧
      ∀ k ∈ active B, k ≠ t → k ≠ d → Covers v d (P j) (B k)))

omit [Fintype G] in
theorem Selected.no_proposal (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    {p b : I → I} {t : I} {P : I → Finset G} (hp : Parents v B p)
    (hanchor : Anchor B p d t) (htA : t ∈ active B) (w : Proposal v B d t P b) : False := by
  classical
  let T (j : I) := if j ∈ active B then P j else B j
  let f (j : I) := if j ∈ active B then b j else p j
  have ht (j) : (T j).Nonempty := by
    by_cases hj : j ∈ active B
    · rw [show T j = P j from ite_eq_left hj]; exact w.ne j hj
    · rw [show T j = B j from ite_eq_right hj]; exact h.seated j
  have hloc (j) : Local B j (T j) := by
    by_cases hj : j ∈ active B
    · rw [show T j = P j from ite_eq_left hj]; exact w.localTicket j hj
    · rw [show T j = B j from ite_eq_right hj]; exact Local.old B j
  have hdist (j k) (hne : f j ≠ f k) : Disjoint (T j) (T k) := by
    have hjk : j ≠ k := fun e => hne (congrArg f e)
    by_cases hj : j ∈ active B
    · by_cases hk : k ∈ active B
      · simp only [f,T,ite_eq_left hj,ite_eq_left hk] at hne ⊢
        exact w.pairwise j hj k hk hne
      · rw [show T k = B k from ite_eq_right hk]
        exact (hloc j).sep h.toAdmissible hjk
    · rw [show T j = B j from ite_eq_right hj]
      exact ((hloc k).sep h.toAdmissible hjk.symm).symm
  obtain ⟨S,_,hne,C,hseat,huniq,hoff,hon⟩ := h.toAdmissible.physical_rotation
    univ ⟨d,mem_univ _⟩ f T (fun _ _ => mem_univ _) (fun j _ => ht j)
    (fun j _ _ hjk _ => (hloc j).sep h.toAdmissible hjk)
    (fun j _ k _ => hdist j k)
  have himg : S = S.image f := by
    have hsub : S ⊆ S.image f := by
      intro i hi
      obtain ⟨l,hl,he,_⟩ := hon i hi
      exact mem_image.mpr ⟨l,hl,he⟩
    exact eq_of_subset_of_card_le hsub card_image_le
  have hinj : Set.InjOn f ↑S := card_image_iff.mp (congrArg Finset.card himg.symm)
  have hclose (j) (hj : j ∈ S) : f j ∈ S := by
    exact himg.symm ▸ (mem_image_of_mem f hj)
  have hguard (i k) : Covers v i (B i) (C k) := by
    by_cases hk : k ∈ S
    · obtain ⟨l,_,_,he⟩ := hon k hk
      rw [he]
      by_cases hl : l ∈ active B
      · rw [show T l = P l from ite_eq_left hl]
        exact w.guard l hl i
      · rw [show T l = B l from ite_eq_right hl]
        exact h.efx i l
    · rw [hoff k hk]
      exact h.efx i k
  have bill (i) (hi : i ∈ S) :
      value v i (B i) < value v i (C i) ∨
      (i = d ∧ (∃ j ∈ S, j ≠ d) ∧ ∀ k, Covers v i (C i) (C k)) := by
    obtain ⟨j,hj,hji,hCi⟩ := hon i hi
    by_cases hja : j ∈ active B
    · simp only [f,T,ite_eq_left hja] at hji hCi
      rcases w.buyer j hja with hgain | ⟨hd,hjd,hh⟩
      · left
        rw [hCi,← hji]
        exact hgain
      · have hid : i = d := hji.symm.trans hd
        rw [hid] at hCi hi ⊢
        have htd : t ∈ S := hanchor S hi (fun l hl hla => by
          simpa only [f,ite_eq_right hla] using hclose l hl)
        have hforced : b t = d → j = t := by
          intro hbt
          apply hinj hj htd
          simp only [f,ite_eq_left hja,ite_eq_left htA,hd,hbt]
        obtain ⟨hnew,hold⟩ := hh hforced
        refine Or.inr ⟨rfl,⟨j,hj,hjd⟩,?_⟩
        intro k
        rw [hCi]
        by_cases hk : k ∈ S
        · obtain ⟨l,_,_,he⟩ := hon k hk
          rw [he]
          by_cases hl : l ∈ active B
          · rw [show T l = P l from ite_eq_left hl]
            exact hnew l hl
          · rw [show T l = B l from ite_eq_right hl]
            exact covers_of_bare hv _ _ (h.toAdmissible.bare_of_not_active hl)
        · rw [hoff k hk]
          by_cases hka : k ∈ active B
          · exact hold k hka (fun e => hk (e.symm ▸ htd)) (fun e => hk (e.symm ▸ hi))
          · exact covers_of_bare hv _ _ (h.toAdmissible.bare_of_not_active hka)
    · simp only [f,T,ite_eq_right hja] at hji hCi
      left
      rw [hCi,← hji]
      exact hp j hja
  have hC : Admissible v C := by
    refine ⟨hseat,huniq,?_⟩
    intro i j g hg
    by_cases hi : i ∈ S
    · rcases bill i hi with hgt | ⟨_,_,hnew⟩
      · exact (hguard i j g hg).trans hgt.le
      · exact hnew j g hg
    · rw [hoff i hi]
      exact hguard i j g hg
  by_cases hprot : ∃ j ∈ S, j ≠ d
  · have hstrict (j) (hj : j ∈ S) (hjd : j ≠ d) : Better v j (B j) (C j) :=
      Or.inl ((bill j hj).resolve_right (fun k => hjd k.1))
    obtain ⟨j,hj,hjd⟩ := hprot
    refine h.noProtected C hC ?_ ⟨j,hjd,hstrict j hj hjd⟩
    intro k hkd
    by_cases hk : k ∈ S
    · exact Or.inr (hstrict k hk hkd)
    · exact Or.inl (hoff k hk).symm
  · have hstrict (j) (hj : j ∈ S) : Better v j (B j) (C j) :=
      Or.inl ((bill j hj).resolve_right (fun k => hprot k.2.1))
    obtain ⟨j,hj⟩ := hne
    refine h.noGain C hC ?_ ⟨j,hstrict j hj⟩
    intro k
    by_cases hk : k ∈ S
    · exact Or.inr (hstrict k hk)
    · exact Or.inl (hoff k hk).symm

omit [Fintype I] [Fintype G] in
/-- Common one-row assembly, permitting a loss if the new receipts buy
all unchanged heads. -/
theorem Admissible.one_change (h : Admissible v B) (hv : ∀ i g, 0 ≤ v i g)
    (i : I) (T : Finset G) (hne : T.Nonempty) (hl : Local B i T)
    (hg : Guarded v B T) (hcover : ∀ k, k ≠ i → Covers v i T (B k)) :
    ∃ C, Admissible v C ∧ C i = T ∧ ∀ k, k ≠ i → C k = B k := by
  classical
  let C (j : I) := if j = i then T else B j
  have hon : C i = T := ite_eq_left rfl
  have hoff (j) (hj : j ≠ i) : C j = B j := ite_eq_right hj
  refine ⟨C,⟨?_,?_,?_⟩,hon,hoff⟩
  · intro j
    by_cases hj : j = i
    · rw [hj,hon]; exact hne
    · rw [hoff j hj]; exact h.seated j
  · intro j k g hj hk
    by_cases hji : j = i <;> by_cases hki : k = i
    · exact hji.trans hki.symm
    · rw [hji,hon] at hj
      rw [hoff k hki] at hk
      exact (disjoint_left.mp (hl.sep h (Ne.symm hki)) hj hk).elim
    · rw [hki,hon] at hk
      rw [hoff j hji] at hj
      exact (disjoint_left.mp (hl.sep h (Ne.symm hji)) hk hj).elim
    · rw [hoff j hji] at hj
      rw [hoff k hki] at hk
      exact h.unique _ _ _ hj hk
  · intro j k g hmem
    by_cases hj : j = i <;> by_cases hk : k = i
    · exact value_mono_of_nonnegative v hv j (by rw [hj,hk]; exact erase_subset _ _)
    · rw [hoff k hk] at hmem
      rw [hj,hon,hoff k hk]
      exact hcover k hk g hmem
    · rw [hk,hon] at hmem
      rw [hk,hon,hoff j hj]
      exact hg j g hmem
    · rw [hoff k hk] at hmem
      rw [hoff k hk,hoff j hj]
      exact h.efx j k g hmem

/-- A temporary state may change only the last row. The objective still
forbids a strict protected improvement from this state. -/
structure Secondary (v : I → G → ℝ) (d : I) (C : I → Finset G)
    : Prop extends Admissible v C where
  block : ∀ E, Admissible v E →
    (∀ i, i ≠ d → SameOrBetter v i (C i) (E i)) →
    (∃ i, i ≠ d ∧ Better v i (C i) (E i)) → False

omit [Fintype I] [Fintype G] in
theorem Selected.secondary (h : Selected v d B) {C : I → Finset G}
    (hc : Admissible v C) (hoff : ∀ i, i ≠ d → C i = B i) : Secondary v d C := by
  refine ⟨hc,?_⟩
  rintro E he hk ⟨i,hi,hstrict⟩
  refine h.noProtected E he ?_ ⟨i,hi,by rw [← hoff i hi]; exact hstrict⟩
  intro j hj
  rw [← hoff j hj]
  exact hk j hj

theorem Secondary.offer (h : Secondary v d B) (hv : ∀ i g, 0 ≤ v i g)
    {j : I} (hjd : j ≠ d) {g : G} (hg : g ∈ free B) : ∃ T, Ticket v B j g T := by
  have hgj := mem_free.mp hg j
  have hcard := card_insert_of_notMem hgj
  have hweak := value_mono_of_nonnegative v hv j (subset_insert g (B j))
  have hgain : Better v j (B j) (insert g (B j)) := by
    rcases lt_or_eq_of_le hweak with hl | he
    · exact Or.inl hl
    · exact Or.inr ⟨he,by omega⟩
  have hl : Local B j (insert g (B j)) := by
    intro a ha
    rcases mem_insert.mp ha with rfl | hj
    · exact Or.inr (mem_free.mp hg)
    · exact Or.inl hj
  have hbad : ¬ Guarded v B (insert g (B j)) := by
    intro hguard
    obtain ⟨C,hc,hon,hoff⟩ := h.toAdmissible.one_change hv j _ (insert_nonempty _ _) hl
      hguard (fun k _ a ha => (h.efx j k a ha).trans hweak)
    refine h.block C hc ?_ ⟨j,hjd,by rw [hon]; exact hgain⟩
    intro k _
    by_cases hkj : k = j
    · rw [hkj,hon]; exact Or.inr hgain
    · exact Or.inl (hoff k hkj).symm
  unfold Guarded at hbad
  push Not at hbad
  obtain ⟨i,u,hu,hgt⟩ := hbad
  obtain ⟨T,hsub,hne,hw,hguard⟩ :=
    minimal_ticket hv ((insert g (B j)).erase u) ⟨i,hgt⟩
  have hc := card_erase_add_one hu
  have hle := card_le_card hsub
  exact ⟨T,hsub.trans (erase_subset _ _),by omega,hne,hw,hguard⟩

omit [Fintype G] in
theorem Secondary.no_strict_rotation (h : Secondary v d B)
    (f : I → I) (T : I → Finset G) (hd : T d = B d)
    (ht : ∀ j, (T j).Nonempty) (hl : ∀ j, Local B j (T j))
    (hdist : ∀ j k, j ≠ k → Disjoint (T j) (T k))
    (hw : ∀ j, value v (f j) (B (f j)) < value v (f j) (T j))
    (hguard : ∀ j, Guarded v B (T j)) : False := by
  obtain ⟨S,_,hs,C,hneC,huniq,hoff,hon⟩ := h.toAdmissible.physical_rotation
    univ ⟨d,mem_univ _⟩ f T (fun _ _ => mem_univ _) (fun j _ => ht j)
    (fun j _ k hjk _ => (hl j).sep h.toAdmissible hjk)
    (fun j _ k _ hne => hdist j k (fun e => hne (congrArg f e)))
  have gain (i) (hi : i ∈ S) : value v i (B i) < value v i (C i) := by
    obtain ⟨j,_,rfl,he⟩ := hon i hi
    rw [he]
    exact hw j
  have hweak (i) : value v i (B i) ≤ value v i (C i) := by
    by_cases hi : i ∈ S
    · exact (gain i hi).le
    · rw [hoff i hi]
  have hp : ∃ i ∈ S, i ≠ d := by
    obtain ⟨i,hi⟩ := hs
    by_cases hid : i = d
    · obtain ⟨j,hj,_,he⟩ := hon i hi
      refine ⟨j,hj,?_⟩
      intro hjd
      have hgt := gain i hi
      rw [he,hjd,hd,hid] at hgt
      exact (lt_irrefl _ hgt)
    · exact ⟨i,hi,hid⟩
  obtain ⟨i,hi,hid⟩ := hp
  refine h.block C ⟨hneC,huniq,?_⟩ ?_ ⟨i,hid,Or.inl (gain i hi)⟩
  · intro k j a ha
    apply le_trans _ (hweak k)
    by_cases hj : j ∈ S
    · obtain ⟨l,_,_,he⟩ := hon j hj
      rw [he] at ha ⊢
      exact hguard l k a ha
    · rw [hoff j hj] at ha ⊢
      exact h.efx k j a ha
  · intro j _
    by_cases hj : j ∈ S
    · exact Or.inr (Or.inl (gain j hj))
    · exact Or.inl (hoff j hj).symm

/-- A temporary state whose last packet has a strict buyer cannot have
as many free goods as remaining sources. -/
theorem Secondary.too_few_sources (h : Secondary v d B)
    (hv : ∀ i g, 0 ≤ v i g) (A : Finset I) (hd : d ∉ A)
    (hb : ∀ j ∉ A, Wanted v B (B j)) (hc : A.card ≤ (free B).card) : False := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥A ≤ Fintype.card ↥(free B) by simpa only [Fintype.card_coe] using hc)
  have chooseT (j : I) : ∃ T, T.Nonempty ∧ Guarded v B T ∧
      (∀ hj : j ∈ A, Ticket v B j (e ⟨j,hj⟩).val T) ∧ (j ∉ A → T = B j) ∧
      ∃ i, value v i (B i) < value v i T := by
    by_cases hj : j ∈ A
    · obtain ⟨T,hT⟩ := h.offer hv (show j ≠ d by rintro rfl; exact hd hj) (e ⟨j,hj⟩).property
      exact ⟨T,hT.ne,hT.guard,fun _ => hT,fun hn => (hn hj).elim,hT.want⟩
    · exact ⟨B j,h.seated j,fun i => h.efx i j,fun h' => (hj h').elim,fun _ => rfl,hb j hj⟩
  choose T hne hg ht hoff hw using chooseT
  choose f hf using hw
  have hl (j) : Local B j (T j) := by
    by_cases hj : j ∈ A
    · exact (ht j hj).locality (e ⟨j,hj⟩).property
    · rw [hoff j hj]; exact Local.old _ _
  refine h.no_strict_rotation f T (hoff d hd) hne hl ?_ hf hg
  intro j k hne'
  by_cases hj : j ∈ A
  · by_cases hk : k ∈ A
    · refine (ht j hj).separate (ht k hk) h.toAdmissible
        (e ⟨j,hj⟩).property (e ⟨k,hk⟩).property hne' ?_
      intro he
      exact hne' (congrArg Subtype.val (e.injective (Subtype.ext he)))
    · rw [hoff k hk]; exact (hl j).sep h.toAdmissible hne'
  · rw [hoff j hj]; exact ((hl k).sep h.toAdmissible hne'.symm).symm

/-- When the anchor is the unprotected seat itself and chooses its own
demanded ticket, changing only that seat preserves the old protected
receipts. Its strict buyer removes the seat from the source list. -/
theorem Selected.self_ticket (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    (hsrc : sources v B = active B) (hd : d ∈ active B)
    (hcnt : (active B).card ≤ (free B).card + 1)
    {g : G} (hg : g ∈ free B) {R : Finset G} (hr : Ticket v B d g R)
    (hpay : ∀ k ∈ active B, k ≠ d → value v d (B k) ≤ value v d R) : False := by
  classical
  have hc (j) (hj : j ≠ d) : Covers v d R (B j) := by
    by_cases hja : j ∈ active B
    · exact covers_of_whole hv (hpay j hja hj)
    · exact covers_of_bare hv _ _ (h.toAdmissible.bare_of_not_active hja)
  obtain ⟨C,had,hon,hoff⟩ := h.toAdmissible.one_change hv d _ hr.ne
    (hr.locality hg) hr.guard hc
  have hweak (i) : value v i (C i) ≤ value v i (B i) := by
    by_cases hi : i = d
    · rw [hi,hon]
      apply le_of_not_gt
      intro hgt
      exact h.no_single_change d R hr.ne
        (fun j hj => (hr.locality hg).sep h.toAdmissible hj.symm) hr.guard (Or.inl hgt)
    · rw [hoff i hi]
  have hsize : (free B).card ≤ (free C).card := by
    have hb := h.toAdmissible.full_count
    have hc' := had.full_count
    have hsum : (∑ i, (C i).card) ≤ ∑ i, (B i).card := by
      apply sum_le_sum
      intro i _
      by_cases hi : i = d
      · rw [hi,hon]; exact hr.small
      · rw [hoff i hi]
    omega
  apply (h.secondary had hoff).too_few_sources hv ((active B).erase d) (notMem_erase _ _)
  · intro j hj
    by_cases hjd : j = d
    · rw [hjd,hon]
      obtain ⟨i,hi⟩ := hr.want
      exact ⟨i,(hweak i).trans_lt hi⟩
    · have hw : Wanted v B (B j) := by
        by_contra hn
        exact hj (mem_erase.mpr ⟨hjd,hsrc ▸ (mem_sources.mpr hn)⟩)
      obtain ⟨i,hi⟩ := hw
      rw [hoff j hjd]
      exact ⟨i,(hweak i).trans_lt hi⟩
  · have := card_erase_add_one hd
    omega

/-- If a bare unprotected row prefers the anchor's ticket, aim every
active donor at that row. Only the anchor can occur: it is forced into the
selected support and distinct members cannot have the same buyer. -/
theorem Selected.anchor_ticket (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    {p : I → I} {t : I} (hp : Parents v B p) (ha : Anchor B p d t)
    (ht : t ∈ active B) (hnd : d ∉ active B)
    {g : G} (hg : g ∈ free B) {R : Finset G} (hr : Ticket v B t g R)
    (hpay : ∀ k ∈ active B, k ≠ t → value v d (B k) ≤ value v d R) : False := by
  classical
  let P (j : I) := if j = t then R else B j
  have hon : P t = R := ite_eq_left rfl
  have hoff (j) (hj : j ≠ t) : P j = B j := ite_eq_right hj
  refine h.no_proposal hv hp ha ht (P := P) (b := fun _ => d)
    ⟨?_,?_,fun _ _ _ _ hne => (hne rfl).elim,?_,?_⟩
  · intro j _
    by_cases hj : j = t
    · rw [hj,hon]; exact hr.ne
    · rw [hoff j hj]; exact h.seated j
  · intro j _
    by_cases hj : j = t
    · rw [hj,hon]; exact hr.locality hg
    · rw [hoff j hj]; exact Local.old _ _
  · intro j _
    by_cases hj : j = t
    · rw [hj,hon]; exact hr.guard
    · rw [hoff j hj]; exact fun i => h.efx i j
  · intro j hj
    refine Or.inr ⟨rfl,fun e => hnd (e ▸ hj),?_⟩
    intro hforced
    rw [hforced rfl,hon]
    constructor
    · intro k hk
      by_cases hkt : k = t
      · rw [hkt,hon]; exact covers_of_whole hv le_rfl
      · rw [hoff k hkt]; exact covers_of_whole hv (hpay k hk hkt)
    · exact fun k hk hkt _ => covers_of_whole hv (hpay k hk hkt)

omit [Fintype I] [Fintype G] in
/-- Distinct offers with a prescribed donor and a prescribed label. -/
theorem fixed_offers (A : Finset I) (U : Finset G)
    {t : I} (ht : t ∈ A) {g : G} (hg : g ∈ U) (hc : A.card ≤ U.card) :
    ∃ u : I → G, u t = g ∧ (∀ i ∈ A, u i ∈ U) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → u i ≠ u j := by
  classical
  have he : (A.erase t).card ≤ (U.erase g).card := by
    rw [card_erase_of_mem ht,card_erase_of_mem hg]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(A.erase t) ≤ Fintype.card ↥(U.erase g) by
      simpa only [Fintype.card_coe] using he)
  let u (i) := if h : i ∈ A.erase t then (e ⟨i,h⟩).val else g
  have ut : u t = g := dite_eq_right (notMem_erase _ _)
  have ui (i) (hi : i ∈ A.erase t) : u i = (e ⟨i,hi⟩).val := dite_eq_left hi
  have uin (i) (hi : i ∈ A.erase t) : u i ∈ U.erase g := by
    rw [ui i hi]
    exact (e ⟨i,hi⟩).property
  refine ⟨u,ut,?_,?_⟩
  · intro i hi
    by_cases hit : i = t
    · rw [hit,ut]; exact hg
    · exact mem_of_mem_erase (uin i (mem_erase.mpr ⟨hit,hi⟩))
  · intro i hi j hj hij
    by_cases hit : i = t
    · subst i
      rw [ut]
      exact (mem_erase.mp (uin j (mem_erase.mpr ⟨hij.symm,hj⟩))).1.symm
    have hia := mem_erase.mpr ⟨hit,hi⟩
    by_cases hjt : j = t
    · rw [hjt,ut]
      exact (mem_erase.mp (uin i hia)).1
    have hja := mem_erase.mpr ⟨hjt,hj⟩
    rw [ui i hia,ui j hja]
    intro eq
    exact hij (congrArg Subtype.val (e.injective (Subtype.ext eq)))

/-- The unprotected row prefers another source to the anchor's failed
ticket. Offer that source to d, the anchor's ticket to its strict buyer, and
one distinct spare to each further paired source. -/
theorem Selected.other_ticket (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    {p : I → I} {t k : I} (hp : Parents v B p) (ha : Anchor B p d t)
    (ht : t ∈ active B) (hk : k ∈ active B) (hkt : k ≠ t) (hkd : k ≠ d)
    (hcnt : (active B).card ≤ (free B).card + 1)
    (hpair : ∀ i ∈ active B, i ≠ t → i ≠ k → (B i).card ≤ 2)
    {g : G} (hg : g ∈ free B) (hgmax : ∀ a ∈ free B, v d a ≤ v d g)
    {R : Finset G} (hr : Ticket v B t g R) (hgr : g ∈ R)
    (hrk : value v d R ≤ value v d (B k))
    (hpay : ∀ i ∈ active B, i ≠ t → value v d (B i) ≤ value v d (B k)) : False := by
  classical
  let A := (active B).erase k
  have hta : t ∈ A := mem_erase.mpr ⟨hkt.symm,ht⟩
  have hca : A.card ≤ (free B).card := by
    have he := card_erase_add_one hk
    unfold A
    omega
  obtain ⟨u,hut,hu,hinj⟩ := fixed_offers A (free B) hta hg hca
  have hsel (i : I) : ∃ T : Finset G, ∃ r : I,
      (i = k → T = B k ∧ r = d) ∧ (i = t → T = R) ∧
      (i ∈ A → Ticket v B i (u i) T ∧ value v r (B r) < value v r T) := by
    by_cases hik : i = k
    · subst i
      exact ⟨B k,d,fun _ => ⟨rfl,rfl⟩,fun e => (hkt e).elim,
        fun hi => ((notMem_erase _ _) hi).elim⟩
    by_cases hit : i = t
    · subst i
      obtain ⟨r,hw⟩ := hr.want
      exact ⟨R,r,fun e => (hik e).elim,fun _ => rfl,fun _ => ⟨by rw [hut]; exact hr,hw⟩⟩
    by_cases hi : i ∈ A
    · obtain ⟨T,hT⟩ := h.offer hv i (hu i hi)
      obtain ⟨r,hw⟩ := hT.want
      exact ⟨T,r,fun e => (hik e).elim,fun e => (hit e).elim,fun _ => ⟨hT,hw⟩⟩
    · exact ⟨B i,i,fun e => (hik e).elim,fun e => (hit e).elim,fun e => (hi e).elim⟩
  choose P b hk' ht' hA using hsel
  obtain ⟨hpk,hbk⟩ := hk' k rfl
  have hat (i) (hi : i ∈ active B) (hik : i ≠ k) : i ∈ A := mem_erase.mpr ⟨hik,hi⟩
  have hloc (i) (hi : i ∈ active B) : Local B i (P i) := by
    by_cases hik : i = k
    · rw [hik,hpk]; exact Local.old _ _
    · have ha' := hat i hi hik
      exact (hA i ha').1.locality (hu i ha')
  refine h.no_proposal hv hp ha ht (P := P) (b := b) ⟨?_,hloc,?_,?_,?_⟩
  · intro i hi
    by_cases hik : i = k
    · rw [hik,hpk]; exact h.seated k
    · exact (hA i (hat i hi hik)).1.ne
  · intro i hi j hj hne
    have hij : i ≠ j := fun e => hne (congrArg b e)
    by_cases hik : i = k
    · rw [hik,hpk]
      exact ((hloc j hj).sep h.toAdmissible (hij.symm.trans_eq hik)).symm
    by_cases hjk : j = k
    · rw [hjk,hpk]
      exact (hloc i hi).sep h.toAdmissible hik
    have hia := hat i hi hik
    have hja := hat j hj hjk
    exact (hA i hia).1.separate (hA j hja).1 h.toAdmissible
      (hu i hia) (hu j hja) hij (hinj i hia j hja hij)
  · intro i hi
    by_cases hik : i = k
    · rw [hik,hpk]; exact fun j => h.efx j k
    · exact (hA i (hat i hi hik)).1.guard
  · intro i hi
    by_cases hik : i = k
    · subst i
      refine Or.inr ⟨hbk,hkd,?_⟩
      intro _
      rw [hpk]
      constructor
      · intro j hj
        by_cases hjk : j = k
        · rw [hjk,hpk]; exact covers_of_whole hv le_rfl
        by_cases hjt : j = t
        · rw [hjt,ht' t rfl]; exact covers_of_whole hv hrk
        have hja := hat j hj hjk
        have hT := (hA j hja).1
        apply covers_of_atoms hv (hT.small.trans (hpair j hj hjt hjk))
        intro a ha'
        rcases mem_insert.mp (hT.sub ha') with he | ha'
        · rw [he]
          exact (hgmax _ (hu j hja)).trans (atom_below_whole hv hrk hgr)
        · exact atom_below_whole hv (hpay j hj hjt) ha'
      · exact fun j hj hjt _ => covers_of_whole hv (hpay j hj hjt)
    · exact Or.inl (hA i (hat i hi hik)).2

/-- One argument disposes of the two-source arbitrary-size case and the
three-source pair case. All source packets and their cardinalities refer to
the original assignment. -/
theorem Selected.eliminate_last (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    (hsrc : sources v B = active B) (hlo : 2 ≤ (active B).card)
    (hcnt : (active B).card ≤ (free B).card + 1)
    (hshape : (active B).card = 2 ∨ ∀ i ∈ active B, (B i).card = 2) : False := by
  classical
  obtain ⟨p,hp,t,ht,ha⟩ := h.anchor hsrc
  have htd (hd : d ∈ active B) : t = d := by
    apply mem_singleton.mp
    refine ha {d} (mem_singleton_self d) ?_
    intro j hj hn
    exact (hn ((mem_singleton.mp hj).symm ▸ hd)).elim
  have he := card_erase_add_one ht
  have hne : ((active B).erase t).Nonempty := card_pos.mp (by omega)
  obtain ⟨k,hka,hmax⟩ := exists_max_image ((active B).erase t) (fun i => value v d (B i)) hne
  obtain ⟨hkt,hk⟩ := mem_erase.mp hka
  have hkd : k ≠ d := by
    intro e
    exact hkt (e.trans (htd (e ▸ hk)).symm)
  have hpay (i) (hi : i ∈ active B) (hit : i ≠ t) : value v d (B i) ≤ value v d (B k) :=
    hmax i (mem_erase.mpr ⟨hit,hi⟩)
  have hpair (i) (hi : i ∈ active B) (hit : i ≠ t) (hik : i ≠ k) : (B i).card ≤ 2 := by
    rcases hshape with h2 | h2
    · have hh : ((active B).erase t).card ≤ 1 := by omega
      exact (hik (card_le_one_iff.mp hh (mem_erase.mpr ⟨hit,hi⟩) hka)).elim
    · exact (h2 i hi).le
  obtain ⟨g,hg,hgmax⟩ := exists_max_image (free B) (v d) (card_pos.mp (by omega))
  obtain ⟨R,hr⟩ := h.offer hv t hg
  have hst : Source v B t := mem_sources.mp (hsrc.symm ▸ ht)
  have hgr := hr.contains_offer hst hv
  rcases le_total (value v d R) (value v d (B k)) with hrk | hkr
  · exact h.other_ticket hv hp ha ht hk hkt hkd hcnt hpair hg hgmax hr hgr hrk hpay
  have hpR (i) (hi : i ∈ active B) (hit : i ≠ t) : value v d (B i) ≤ value v d R :=
    (hpay i hi hit).trans hkr
  by_cases hd : d ∈ active B
  · have ht' := htd hd
    subst t
    exact h.self_ticket hv hsrc hd hcnt hg hr hpR
  · exact h.anchor_ticket hv hp ha ht hd hg hr hpR

/-- [252] with zero initial floors, at the actual priority maximum. -/
theorem Selected.frontier (h : Selected v d B) (hv : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5) :
    (∃ a : OwnerMap I G, IsEFX v a) ∨
    ((free B).card = 1 ∧ (Shape322 B ∨ Shape2222 B)) := by
  rcases h.preliminary hv hex with hc | hgood | ⟨hf,hs,ha⟩ | ⟨hf,hs,ha,hp⟩
  · exact Or.inl hc
  · exact Or.inr hgood
  · exact (h.eliminate_last hv hs (by omega) (by omega) (Or.inl ha)).elim
  · exact (h.eliminate_last hv hs (by omega) (by omega) (Or.inr hp)).elim

/-- [405] funded entrance, with neither shape assumed. The same selected
allocation witnesses the actual literal EFX inequalities, disjointness,
the lone spare, physical size, and every row's bank for every core good. -/
theorem exists_frontier (d : I) (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5) :
    (∃ a : OwnerMap I G, IsEFX v a) ∨
    ∃ B, Selected v d B ∧ (free B).card = 1 ∧
      (∀ i g, g ∈ core B → v i g ≤ value v i (B i)) ∧
      ((Shape322 B ∧ (core B).card = 8) ∨ (Shape2222 B ∧ (core B).card = 9)) := by
  obtain ⟨B,h⟩ := exists_selected v d hv (by omega)
  rcases h.frontier hv hex with hc | ⟨hf,hshape⟩
  · exact Or.inl hc
  refine Or.inr ⟨B,h,hf,h.core_paid hv,?_⟩
  have he := h.toAdmissible.core_card hex
  rcases hshape with h3 | h4
  · exact Or.inl ⟨h3,by rw [he,h3.1]⟩
  · exact Or.inr ⟨h4,by rw [he,h4.1]⟩

#print axioms Selected.eliminate_last
#print axioms Selected.frontier
#print axioms exists_frontier
end EFXNPlusFive.Early
