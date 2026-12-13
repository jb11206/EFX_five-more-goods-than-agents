import EFXNPlusFive.OneSideStock

/-!
# One-row moves and the guarded terminal

Maximise the sum only on A among the actual stocks. A strict demand on A
for a head of the loose packet always has the same type as the loose
body. Exchange that head for the buyer's packet, with the omitted label
as the new low spare. In particular a bare release is not a separate stop.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour Early
open EFXNPlusFive.Quartet (Clear Walk Route)

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {A : Finset I} {h k z : G}
    {f : I → G} {rank : I → ℕ} {B P : I → Finset G} {r a : I} {X : Finset G}

def Optimal (v : I → G → ℝ) (B : I → Finset G) (A : Finset I)
    (h k : G) (r : I) (P : I → Finset G) : Prop :=
  ∀ Q z, Stock v B A h k r Q z → (∑ i ∈ A, value v i (Q i)) ≤ ∑ i ∈ A, value v i (P i)

def bank (B : I → Finset G) (A : Finset I) (P : I → Finset G) (i : I) : Finset G :=
  if i ∈ A then P i else B i

def change (P : I → Finset G) (r : I) (X : Finset G) (i : I) : Finset G :=
  if i = r then X else P i

omit [Fintype I] [Fintype G] [DecidableEq G] in
@[simp] theorem change_on : change P r X r = X := ite_eq_left rfl

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem change_off {i : I} (hi : i ≠ r) : change P r X i = P i := ite_eq_right hi

theorem Setting.optimum (s : Setting v B rank A f h k r) :
    ∃ P z, Stock v B A h k r P z ∧ Optimal v B A h k r P := by
  classical
  let D := univ.filter (fun P => ∃ z, Stock v B A h k r P z)
  obtain ⟨P,z,hP⟩ := s.stock
  have hne : D.Nonempty := ⟨P,mem_filter.mpr ⟨mem_univ _,z,hP⟩⟩
  obtain ⟨Q,hQ,hbest⟩ := exists_max_image D (fun T => ∑ i ∈ A, value v i (T i)) hne
  obtain ⟨w,hqw⟩ := (mem_filter.mp hQ).2
  exact ⟨Q,w,hqw,fun R u hru => hbest R (mem_filter.mpr ⟨mem_univ _,u,hru⟩)⟩

namespace Stock
variable (u : Stock v B A h k r P z)
include u

omit [DecidableEq I] in
theorem sep (hx : X ⊆ insert z (P r)) {i : I} (hi : i ≠ r) : Disjoint X (P i) := by
  apply disjoint_left.mpr
  intro x hxx hxi
  rcases mem_insert.mp (hx hxx) with rfl | hxr
  · exact u.unused i hxi
  · exact hi (u.unique i r x hxi hxr)

theorem change_unique (hx : X ⊆ insert z (P r)) :
    ∀ i j g, g ∈ change P r X i → g ∈ change P r X j → i = j := by
  intro i j g hi hj
  by_cases hir : i = r <;> by_cases hjr : j = r
  · exact hir.trans hjr.symm
  · rw [hir,change_on] at hi
    rw [change_off hjr] at hj
    exact (disjoint_left.mp (u.sep hx hjr) hi hj).elim
  · rw [hjr,change_on] at hj
    rw [change_off hir] at hi
    exact (disjoint_left.mp (u.sep hx hir) hj hi).elim
  · rw [change_off hir] at hi
    rw [change_off hjr] at hj
    exact u.unique _ _ _ hi hj

theorem bill (s : Setting v B rank A f h k r) (i) (x) (hx : x ∈ core B) :
    v i x ≤ value v i (bank B A P i) := by
  by_cases hi : i ∈ A
  · rw [bank,ite_eq_left hi]
    exact u.at_price s (fun he => s.pivot.out (he ▸ hi)) _ hx
  · rw [bank,ite_eq_right hi]
    exact s.old.three.paid i x hx

theorem head_type (s : Setting v B rank A f h k r) (ha : a ∈ A)
    {x : G} (hx : x ∈ insert z (P r))
    (hgt : value v a (P a) < value v a ((insert z (P r)).erase x)) :
    (x ∈ core B ∧ x ≠ h ∧ x ≠ k) ∧
      Body v (core B) h k ((insert z (P r)).erase x) := by
  let Y := (insert z (P r)).erase x
  have hxr : x ∉ Y := notMem_erase _ _
  have hsub : Y ⊆ insert z (P r) := erase_subset _ _
  have hc : Y.card = (P r).card := by
    rw [card_erase_of_mem hx,card_insert_of_notMem (u.unused r)]
    omega
  have hpay := u.at_price s (show a ≠ r from fun he => s.pivot.out (he ▸ ha))
  rcases u.body r with hbare | hmark | hlow
  · obtain ⟨y,hy,he⟩ := hbare
    have heq : x = z := by
      rcases mem_insert.mp hx with h | h
      · exact h
      rw [he,mem_singleton] at h
      subst x
      have hs : (insert z (P r)).erase y ⊆ {z} := by
        intro b hb
        have hm := (mem_erase.mp hb).2
        rw [he,mem_insert,mem_singleton] at hm
        exact mem_singleton.mpr (hm.resolve_right (mem_erase.mp hb).1)
      have hz : value v a {z} ≤ value v a (P a) := by
        simpa [value] using hpay z u.spare.1
      exact (not_lt_of_ge ((value_mono_of_nonnegative v s.nn a hs).trans hz) hgt).elim
    subst x
    rw [erase_insert (u.unused r)]
    exact ⟨u.spare,Or.inl ⟨y,hy,he⟩⟩
  · obtain ⟨hcP,h2,hmarker⟩ := hmark
    have hinc := insert_subset u.spare.1 hcP
    have hxC := hinc hx
    have hY : FundedPair v (core B) a Y :=
      ⟨hc.trans h2,hsub.trans hinc,fun g hg => (hpay g hg).trans hgt.le⟩
    have hy : h ∈ Y ∨ k ∈ Y := by
      by_cases hhy : h ∈ Y
      · exact Or.inl hhy
      · exact Or.inr (s.needs_k ha hY hhy)
    have hn (g) (hg : g ∈ Y) : g = z ∨ g ∈ P r := mem_insert.mp (hsub hg)
    rcases hmarker with ⟨_,hkn⟩ | ⟨_,hhn⟩
    · have hkY : k ∉ Y := fun hk => (hn _ hk).elim u.spare.2.2.symm hkn
      have hhY := hy.resolve_right hkY
      have hxk : x ≠ k := fun e => (mem_insert.mp hx).elim
        (fun ex => u.spare.2.2 (ex.symm.trans e)) (fun hm => hkn (e ▸ hm))
      exact ⟨⟨hxC,fun e => hxr (e.symm ▸ hhY),hxk⟩,
        Or.inr (Or.inl ⟨hY.inside,hY.two,Or.inl ⟨hhY,hkY⟩⟩)⟩
    · have hhY : h ∉ Y := fun hh => (hn _ hh).elim u.spare.2.1.symm hhn
      have hkY := hy.resolve_left hhY
      have hxh : x ≠ h := fun e => (mem_insert.mp hx).elim
        (fun ex => u.spare.2.1 (ex.symm.trans e)) (fun hm => hhn (e ▸ hm))
      exact ⟨⟨hxC,hxh,fun e => hxr (e.symm ▸ hkY)⟩,
        Or.inr (Or.inl ⟨hY.inside,hY.two,Or.inr ⟨hkY,hhY⟩⟩)⟩
  · have hcP := insert_subset u.spare.1 hlow.1
    have hhn : h ∉ insert z (P r) :=
      fun hm => (mem_insert.mp hm).elim u.spare.2.1.symm hlow.2.2.1
    have hkn : k ∉ insert z (P r) :=
      fun hm => (mem_insert.mp hm).elim u.spare.2.2.symm hlow.2.2.2.1
    exact ⟨⟨hcP hx,fun e => hhn (e ▸ hx),fun e => hkn (e ▸ hx)⟩,
      Or.inr (Or.inr ⟨hsub.trans hcP,hc.trans hlow.2.1,fun hh => hhn (hsub hh),
        fun hk => hkn (hsub hk),(u.low_pool s hlow).mono hsub⟩)⟩

/-- A single inside improvement gives a genuinely new stock. It may
release a pure packet; the released packet remains whole in the pool. -/
theorem inside_guard (s : Setting v B rank A f h k r) (opt : Optimal v B A h k r P)
    (ha : a ∈ A) : Covers v a (P a) (insert z (P r)) := by
  intro x hx
  by_contra! hgt
  obtain ⟨hxl,hbody⟩ := u.head_type s ha hx hgt
  let Y := (insert z (P r)).erase x
  let D := change P r Y
  let σ := Equiv.swap a r
  let Q (j) := D (σ j)
  have har : a ≠ r := fun he => s.pivot.out (he ▸ ha)
  have hsub : Y ⊆ insert z (P r) := erase_subset _ _
  have hon : D r = Y := change_on
  have hoff (j) (hj : j ≠ r) : D j = P j := change_off hj
  have hqa : Q a = Y := by simp [Q,σ,hon]
  have hqr : Q r = P a := by simp [Q,σ,hoff a har]
  have hqo (j) (hja : j ≠ a) (hjr : j ≠ r) : Q j = P j := by
    unfold Q; rw [show σ j = j from Equiv.swap_apply_of_ne_of_ne hja hjr,hoff j hjr]
  have hsize (j) : (D j).card = (P j).card := by
    by_cases hj : j = r
    · rw [hj,hon]; unfold Y; rw [card_erase_of_mem hx,card_insert_of_notMem (u.unused r)]
      omega
    · rw [hoff j hj]
  have hne (j) : x ∉ D j := by
    by_cases hj : j = r
    · rw [hj,hon]; exact notMem_erase _ _
    · rw [hoff j hj]; exact disjoint_left.mp (u.sep (Subset.refl _) hj) hx
  have hc (g) (hg : g ≠ x) : ∃ j, g ∈ D j := by
    by_cases hm : g ∈ insert z (P r)
    · exact ⟨r,by rw [hon]; exact mem_erase.mpr ⟨hg,hm⟩⟩
    · obtain ⟨j,hj⟩ := u.cover g (fun he => hm (mem_insert.mpr (Or.inl he)))
      have hjr : j ≠ r := fun he => hm (mem_insert_of_mem (he ▸ hj))
      exact ⟨j,by rw [hoff j hjr]; exact hj⟩
  have hb (j) : Body v (core B) h k (D j) := by
    by_cases hj : j = r
    · rw [hj,hon]; exact hbody
    · rw [hoff j hj]; exact u.body j
  have hQ : Stock v B A h k r Q x := by
    refine ⟨hxl,fun j => hne (σ j),?_,
      fun i j g hi hj => σ.injective (u.change_unique hsub _ _ g hi hj),
      fun i => hb (σ i),?_,?_,?_,?_⟩
    · intro g hg
      obtain ⟨j,hj⟩ := hc g hg
      exact ⟨σ.symm j,by simpa [Q] using hj⟩
    · intro i j hi hj
      apply σ.injective
      apply u.one
      · rw [← hsize]; exact hi
      · rw [← hsize]; exact hj
    · intro i hir
      by_cases hia : i = a
      · rw [hia,hqa]
        exact Or.inr (Or.inl ((same_value (u.gain a har)).trans_lt hgt))
      · rw [hqo i hia hir]; exact u.gain i hir
    · intro i hi hir
      rw [hqo i (fun he => hi (he.symm ▸ ha)) hir]
      exact u.fixed _ hi hir
    · refine ⟨a,?_⟩
      rw [hqr]
      exact (same_value (u.gain a har)).trans
        (value_mono_of_nonnegative v s.nn a (subset_insert x (P a)))
  apply (opt Q x hQ).not_gt
  apply sum_lt_sum _ ⟨a,ha,by rw [hqa]; exact hgt⟩
  intro j hj
  by_cases hja : j = a
  · rw [hja,hqa]; exact hgt.le
  · rw [hqo j hja (fun he => s.pivot.out (he ▸ hj))]

end Stock

/-- The actual outside strict path may be taken entirely in the exterior.
Every other row remains fixed by its permutation. -/
theorem Setting.outside_route (s : Setting v B rank A f h k r) (ha : a ∉ A) :
    ∃ σ : Equiv.Perm I, σ a = r ∧ ∀ i, i ≠ a →
      σ i = i ∨ (i ∉ A ∧ σ i ∉ A ∧ Buy v B i (σ i)) := by
  let R (i j : I) := i ∉ A ∧ j ∉ A ∧ Buy v B i j
  have hc : Clear R := by
    intro S hn
    obtain ⟨i,hi,hno⟩ := clear_buy s.old S hn
    exact ⟨i,hi,fun j hj he => hno j hj he.2.2⟩
  obtain ⟨u,hno,hu⟩ := Quartet.source_path hc a
  have hua : u ∉ A := by
    rcases hu.cases_head with he | ⟨j,hj,_⟩
    · exact he.symm ▸ ha
    · exact hj.1
  have hur : u = r := by
    by_contra hn
    obtain ⟨j,hj⟩ := bare_buyer s.old s.nn (s.pivot.bare u hua hn)
    exact hno j ⟨s.pivot.closed u hua hn j hj,hua,hj⟩
  obtain ⟨σ,hσ⟩ := Quartet.route hc hu
  exact ⟨σ,hσ.endslot.trans hur,hσ.loose⟩

namespace Stock
variable (u : Stock v B A h k r P z)
include u

/-- A demand at an exterior row is impossible: deliver the real ticket
and shift its predecessors, retaining the whole new assignment on A. -/
theorem no_outside (s : Setting v B rank A f h k r) (ha : a ∉ A)
    (hx : X ⊆ insert z (P r)) (hne : X.Nonempty)
    (hg : Guarded v (bank B A P) X) (hgt : value v a (B a) < value v a X) : False := by
  obtain ⟨σ,hσ,hstep⟩ := s.outside_route ha
  let C (j) := change P r X (σ j)
  have hca : C a = X := by simp [C,hσ]
  have hco (j) (hj : j ≠ a) : C j = P (σ j) :=
    change_off (fun he => hj (σ.injective (he.trans hσ.symm)))
  have hc (j) : SameOrBetter v j (B j) (C j) ∧
      value v j (bank B A P j) ≤ value v j (C j) := by
    by_cases hj : j = a
    · rw [hj,hca,bank,ite_eq_right ha]
      exact ⟨Or.inr (Or.inl hgt),hgt.le⟩
    rw [hco j hj]
    have hsr : σ j ≠ r := fun he => hj (σ.injective (he.trans hσ.symm))
    rcases hstep j hj with he | ⟨hja,hsa,hbuy⟩
    · rw [he] at hsr ⊢
      refine ⟨u.gain j hsr,?_⟩
      by_cases hja : j ∈ A
      · rw [bank,ite_eq_left hja]
      · rw [bank,ite_eq_right hja]
        exact same_value (u.gain j hsr)
    · rw [u.fixed _ hsa hsr,bank,ite_eq_right hja]
      exact ⟨Or.inr (Or.inl hbuy),le_of_lt hbuy⟩
  have had : Admissible v C := by
    refine ⟨?_,fun i j g hi hj => σ.injective (u.change_unique hx _ _ g hi hj),?_⟩
    · intro j
      by_cases hj : j = a
      · rw [hj,hca]; exact hne
      · rw [hco j hj]; exact (u.body _).ne
    · intro i j g hmem
      apply le_trans _ (hc i).2
      by_cases hj : j = a
      · rw [hj,hca] at hmem ⊢
        exact hg i g hmem
      · rw [hco j hj] at hmem ⊢
        exact (u.body _).covers s.nn (u.bill s i) g hmem
  obtain ⟨_,hs⟩ := selected_322 s.old
  exact hs.noGain C had (fun i => (hc i).1) ⟨a,Or.inl (by rw [hca]; exact hgt)⟩

/-- At the actual finite optimum every deletion from the loose packet
is covered at the combined bank. The old price is used only outside A. -/
theorem guard (s : Setting v B rank A f h k r) (opt : Optimal v B A h k r P) :
    Guarded v (bank B A P) (insert z (P r)) := by
  intro i x hx
  by_contra! hgt
  obtain ⟨T,hsub,hne,⟨j,hj⟩,hguard⟩ :=
    minimal_ticket s.nn ((insert z (P r)).erase x) ⟨i,hgt⟩
  by_cases hja : j ∈ A
  · rw [bank,ite_eq_left hja] at hj
    exact (not_lt_of_ge ((value_mono_of_nonnegative v s.nn j hsub).trans
      (u.inside_guard s opt hja x hx))) hj
  · rw [bank,ite_eq_right hja] at hj
    exact u.no_outside s hja (hsub.trans (erase_subset _ _)) hne hguard hj

end Stock

#print axioms Stock.inside_guard
#print axioms Stock.no_outside
#print axioms Stock.guard
end EFXNPlusFive.OneSide
