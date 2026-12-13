import EFXNPlusFive.CommonInnerProjection

/-! Exact two-side closure. The paid exterior projection and the two
root remount can be spliced only if they use disjoint label inventories.
When there is one triple, its literal pair heads are paid explicitly.
Otherwise the same physical splice is a four-pair paid entrance. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O L R : I → Finset G} {t : I}
  {C E U D : Finset G} {h z : G}

noncomputable def splice (v : I → G → ℝ) (O L R : I → Finset G) (t : I)
    (i : I) : Finset G := by
  classical
  exact if Home v O t i then R i else L i

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
@[simp] theorem splice_home {i : I} (home : Home v O t i) :
    splice v O L R t i = R i := by simp [splice,home]

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
@[simp] theorem splice_outer {i : I} (out : ¬ Home v O t i) :
    splice v O L R t i = L i := by simp [splice,out]

/-- The exact image of one assignment restricted to its intended side. -/
structure SideInventory (Y : I → Prop) (B : I → Finset G) (E : Finset G) : Prop where
  image : ∀ x, x ∈ E ↔ ∃ i, Y i ∧ x ∈ B i
  unique : ∀ i j, Y i → Y j → ∀ x, x ∈ B i → x ∈ B j → i = j

omit [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G] in
theorem splice_unique (l : SideInventory (fun i => ¬ Home v O t i) L E)
    (r : SideInventory (Home v O t) R U) (sep : Disjoint E U) :
    ∀ i j x, x ∈ splice v O L R t i → x ∈ splice v O L R t j → i = j := by
  intro i j x hi hj
  by_cases a : Home v O t i <;> by_cases b : Home v O t j
  · exact r.unique i j a b x (by simpa [splice,a] using hi) (by simpa [splice,b] using hj)
  · exact False.elim (disjoint_left.mp sep
      ((l.image x).mpr ⟨j,b,by simpa [splice,b] using hj⟩)
      ((r.image x).mpr ⟨i,a,by simpa [splice,a] using hi⟩))
  · exact False.elim (disjoint_left.mp sep
      ((l.image x).mpr ⟨i,a,by simpa [splice,a] using hi⟩)
      ((r.image x).mpr ⟨j,b,by simpa [splice,b] using hj⟩))
  · exact l.unique i j a b x (by simpa [splice,a] using hi) (by simpa [splice,b] using hj)

omit [Fintype I] [DecidableEq I] in
theorem splice_lit (l : SideInventory (fun i => ¬ Home v O t i) L E)
    (r : SideInventory (Home v O t) R U) (sep : Disjoint E U)
    (all : E ∪ U = univ) (sizes : ∀ i, (splice v O L R t i).card ≤ 2 ∨ splice v O L R t i = D)
    (core : ∀ i, (splice v O L R t i).card = 2 → splice v O L R t i ⊆ insert z C)
    (nn : ∀ i x, 0 ≤ v i x) (top : ∀ i x, x ∈ C → v i x ≤ v i h)
    (price : ∀ i, v i h ≤ value v i (splice v O L R t i) ∧
      v i z ≤ value v i (splice v O L R t i) ∧ Heads v i D (value v i (splice v O L R t i))) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  apply exists_efx_of_bundles v (splice v O L R t)
  · intro x
    have here : x ∈ E ∪ U := by rw [all]; exact mem_univ _
    rcases mem_union.mp here with le|ri
    · obtain ⟨i,hi,hx⟩ := (l.image x).mp le
      exact ⟨i,by simpa [splice,hi] using hx⟩
    obtain ⟨i,hi,hx⟩ := (r.image x).mp ri
    exact ⟨i,by simpa [splice,hi] using hx⟩
  · exact splice_unique l r sep
  intro i j x hx
  rcases sizes j with sm|big
  · by_cases pair : (splice v O L R t j).card = 2
    · have one : ((splice v O L R t j).erase x).card = 1 := by
        rw [card_erase_of_mem hx,pair]
      obtain ⟨y,hy⟩ := card_eq_one.mp one
      have mem : y ∈ splice v O L R t j :=
        mem_of_mem_erase (by rw [hy]; exact mem_singleton_self _)
      rw [hy]
      simp only [value,sum_singleton]
      rcases mem_insert.mp (core j pair mem) with eq|hc
      · rw [eq]; exact (price i).2.1
      exact (top i y hc).trans (price i).1
    have one : (splice v O L R t j).card = 1 := by
      have := card_pos.mpr ⟨x,hx⟩
      omega
    have empty : (splice v O L R t j).erase x = ∅ := by
      apply card_eq_zero.mp
      rw [card_erase_of_mem hx,one]
    rw [empty]
    simpa [value] using value_nonnegative v nn i (splice v O L R t i)
  · rw [big] at hx ⊢
    exact (price i).2.2 _ hx

omit [Fintype G] [Fintype I] [DecidableEq I] in
theorem splice_paid (l : SideInventory (fun i => ¬ Home v O t i) L E)
    (r : SideInventory (Home v O t) R U) (sep : Disjoint E U)
    (all : ∀ x, x ∉ insert z C → x ∈ E ∪ U)
    (P : Finset I) (four : P.card = 4)
    (pair : ∀ i ∈ P, (splice v O L R t i).card = 2 ∧ splice v O L R t i ⊆ insert z C)
    (bare : ∀ i ∉ P, ∃ x, x ∉ insert z C ∧ splice v O L R t i = {x})
    (top : ∀ i x, x ∈ C → v i x ≤ v i h)
    (price : ∀ i, v i h ≤ value v i (splice v O L R t i) ∧
      v i z ≤ value v i (splice v O L R t i)) :
    PaidFour v (insert z C) P (splice v O L R t) := by
  refine ⟨four,pair,bare,?_,splice_unique l r sep,?_⟩
  · intro x out
    rcases mem_union.mp (all x out) with le|ri
    · obtain ⟨i,hi,hx⟩ := (l.image x).mp le
      exact ⟨i,by simpa [splice,hi] using hx⟩
    obtain ⟨i,hi,hx⟩ := (r.image x).mp ri
    exact ⟨i,by simpa [splice,hi] using hx⟩
  intro i x hx
  rcases mem_insert.mp hx with rfl|hc
  · exact (price i).2
  exact (top i x hc).trans (price i).1

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem SideInventory.permute {Y : I → Prop} {B : I → Finset G}
    (s : SideInventory Y B E) (τ : Equiv.Perm I) (closed : ∀ i, Y (τ i) ↔ Y i) :
    SideInventory Y (B ∘ τ) E := by
  refine ⟨?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i,hi,mem⟩ := (s.image x).mp hx
      have ki : Y (τ.symm i) := (closed _).mp (by simpa using hi)
      exact ⟨τ.symm i,ki,by simpa using mem⟩
    rintro ⟨i,hi,mem⟩
    exact (s.image x).mpr ⟨τ i,(closed _).mpr hi,mem⟩
  intro i j hi hj x hx hy
  exact τ.injective (s.unique _ _ ((closed _).mpr hi) ((closed _).mpr hj) x hx hy)

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem inner_splice_prices (nn : ∀ i x, 0 ≤ v i x) {e k : I} {K H : Finset G}
    (rk : R k = K) (re : R e = H) (hH : h ∈ H)
    (old : ∀ i, Home v O t i → v i h ≤ value v i (O i))
    (high : v k h ≤ value v k K)
    (gain : ∀ i, i ≠ k → i ≠ e → value v i (O i) ≤ value v i (R i))
    (low : ∀ i, Home v O t i → v i z ≤ v i h ∧ value v i D ≤ v i h)
    (outside : ∀ i, ¬ Home v O t i → v i h ≤ value v i (L i) ∧
      v i z ≤ value v i (L i) ∧ Heads v i D (value v i (L i))) :
    ∀ i, v i h ≤ value v i (splice v O L R t i) ∧
      v i z ≤ value v i (splice v O L R t i) ∧ Heads v i D (value v i (splice v O L R t i)) := by
  intro i
  by_cases home : Home v O t i
  · rw [splice_home home]
    have floor : v i h ≤ value v i (R i) := by
      by_cases ik : i = k
      · subst i
        rwa [rk]
      by_cases ie : i = e
      · subst i
        rw [re]
        exact atom_le nn _ hH
      exact (old i home).trans (gain i ik ie)
    obtain ⟨bare,retained⟩ := low i home
    exact ⟨floor,bare.trans floor,heads_of_ge nn (retained.trans floor)⟩
  rw [splice_outer home]
  exact outside i home

#print axioms inner_splice_prices
#print axioms splice_lit
#print axioms splice_paid
end EFXNPlusFive.CommonTopMenu
