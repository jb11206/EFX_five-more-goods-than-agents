import EFXNPlusFive.ProtectedGeometry

/-!
# A common physical prefix for every first mobile choice

One cannot reorder the low rows and presume that their singleton labels
stay put. Here a prefix is fixed by an actual lexicographic maximum, with
all high rows and then as many optimal low singletons as possible. Each
permitted suffix order is reoptimised, and agreement of the prefix is
proved using injectivity of physical subset prices on those rows.
-/
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous
open Finset PaidFour Quartet ProtectedStop
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P D : Finset I} {B : I → Finset G}
  {h c d x y : G} {ρ i j r t : I} {p : I → ℕ}


variable {a b u : I} {q : G} {R T : Finset G}


variable {l m n f g : G} {w : I}


variable {M : Finset I} {A U : I → Finset G} {e k : G} {p' : I → ℕ}

def Fixed (M : Finset I) (U B : I → Finset G) : Prop :=
  ∀ j ∉ M, B j = U j

structure Prefix (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I)
    (M : Finset I) (B : I → Finset G) (c d : G) (p : I → ℕ) : Prop where
  deck : Deck v C h ρ B c d
  order : Priority v C h p
  opt : Optimal v C h ρ B p
  low : ∀ i ∈ M, ¬Top v C i h
  early : ∀ j ∉ M, ∀ i ∈ M, p j < p i
  bare : ∀ j ∉ M, ¬Top v C j h → ∃ q, q ∉ C ∧ B j = {q}

structure First (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I)
    (M : Finset I) (U : I → Finset G) (i : I)
    (B : I → Finset G) (c d : G) (p : I → ℕ) : Prop extends Prefix v C h ρ M B c d p where
  mem : i ∈ M
  fixed : Fixed M U B
  front : ∀ j ∈ M, j ≠ i → p i < p j
  pair : (B i).card = 2

def Available (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I) (M : Finset I) :=
  ∃ B c d p, Prefix v C h ρ M B c d p

theorem Prefix.high (s : Prefix v C h ρ M B c d p) (hi : Top v C i h) : i ∉ M :=
  fun im => s.low _ im hi

theorem Prefix.ordinary (s : Prefix v C h ρ M B c d p) (im : i ∈ M) : i ≠ ρ :=
  fun e => s.high s.deck.peak (e ▸ im)

theorem Prefix.mobile (s : Prefix v C h ρ M B c d p) (low : ¬Top v C i h)
    (pair : (B i).card = 2) : i ∈ M := by
  by_contra ni
  obtain ⟨q,_,eq⟩ := s.bare _ ni low
  simp [eq] at pair

theorem Prefix.moved (s : Prefix v C h ρ M B c d p)
    (gen : ∀ j, Function.Injective (value v j))
    (sa : Deck v C h ρ A e k) (im : i ∈ M)
    (weak : ∀ j, j ≠ i → value v j (B j) ≤ value v j (A j)) :
    Fixed M B A := by
  intro j nj
  have ji := s.early _ nj _ im
  have ne : j ≠ i := fun eq => nj (eq.symm ▸ im)
  apply gen
  refine le_antisymm (s.opt _ _ _ sa j ?_) (weak j ne)
  intro l lj
  exact weak l (fun e => (lj.trans ji).ne (congrArg p e))

/-- Promote a single mobile row, keeping every rank in the fixed part
identical and retaining the high-before-low discipline. -/
theorem Prefix.rerank (s : Prefix v C h ρ M B c d p) (im : i ∈ M) :
    ∃ p' : I → ℕ, Priority v C h p' ∧ (∀ j ∉ M, p' j = p j) ∧
      (∀ j ∉ M, ∀ l ∈ M, p' j < p' l) ∧
      (∀ j ∈ M, j ≠ i → p' i < p' j) := by
  let n := univ.sup p + 1
  let q (j : I) := if j ∈ M then if j = i then n else n + 1 + p j else p j
  have high (j : I) (jm : j ∈ M) : n ≤ q j := by
    by_cases ji : j = i
    · simp [q,ji,im]
    · simp [q,jm,ji]; omega
  have same (j : I) (nj : j ∉ M) : q j = p j := by simp [q,nj]
  have early (j : I) (nj : j ∉ M) (l : I) (lm : l ∈ M) : q j < q l := by
    have lt : p j < n := Nat.lt_succ_of_le (le_sup (f:=p) (mem_univ j))
    rw [same _ nj]; exact lt.trans_le (high _ lm)
  have first (j : I) (jm : j ∈ M) (ji : j ≠ i) : q i < q j := by
    simp [q,im,jm,ji]; omega
  refine ⟨q,⟨?_,?_⟩,same,early,first⟩
  · intro j l eq
    by_cases jm : j ∈ M
    · by_cases lm : l ∈ M
      · by_cases ji : j = i
        · subst j
          by_contra il
          exact (first _ lm (Ne.symm il)).ne eq
        by_cases li : l = i
        · subst l
          exact ((first _ jm ji).ne eq.symm).elim
        exact s.order.inj (by simpa [q,jm,lm,ji,li] using eq)
      exact ((early _ lm _ jm).ne eq.symm).elim
    · by_cases lm : l ∈ M
      · exact ((early _ jm _ lm).ne eq).elim
      rw [same _ jm,same _ lm] at eq
      exact s.order.inj eq
  · intro j l hj hl
    have nj := s.high hj
    by_cases lm : l ∈ M
    · exact early _ nj _ lm
    rw [same _ nj,same _ lm]
    exact s.order.high j l hj hl

theorem Prefix.agree (s : Prefix v C h ρ M B c d p)
    (gen : ∀ i, Function.Injective (value v i))
    (sa : Deck v C h ρ A e k) (opt : Optimal v C h ρ A p')
    (same : ∀ j ∉ M, p' j = p j)
    (early : ∀ j ∉ M, ∀ l ∈ M, p' j < p' l) :
    Fixed M B A := by
  classical
  intro j nj
  by_contra ne
  let bad := univ.filter fun i => i ∉ M ∧ A i ≠ B i
  have jb : j ∈ bad := mem_filter.mpr ⟨mem_univ _,nj,ne⟩
  obtain ⟨i,ib,least⟩ := exists_min_image bad p ⟨j,jb⟩
  obtain ⟨ni,neq⟩ := (mem_filter.mp ib).2
  have before (l : I) (li : p l < p i) : A l = B l := by
    have nl : l ∉ M := fun lm => (s.early _ ni _ lm).not_ge li.le
    by_contra ne'
    exact li.not_ge (least _ (mem_filter.mpr ⟨mem_univ _,nl,ne'⟩))
  apply neq
  apply gen
  apply le_antisymm
  · exact s.opt _ _ _ sa i (fun l li => by rw [before _ li])
  · apply opt _ _ _ s.deck i
    intro l li
    have nl : l ∉ M := fun lm => (early _ ni _ lm).not_ge li.le
    rw [same _ nl,same _ ni] at li
    rw [before _ li]

theorem Prefix.promote (s : Prefix v C h ρ M B c d p)
    (gen : ∀ i, Function.Injective (value v i)) (im : i ∈ M) :
    ∃ A e k p', Prefix v C h ρ M A e k p' ∧ Fixed M B A ∧
      ∀ j ∈ M, j ≠ i → p' i < p' j := by
  obtain ⟨p',pr,same,early,first⟩ := s.rerank im
  obtain ⟨A,e,k,sa,opt⟩ := optimise s.deck pr
  have agree := s.agree gen sa opt same early
  refine ⟨A,e,k,p',⟨sa,pr,opt,s.low,early,?_⟩,agree,first⟩
  intro j nj low
  rw [agree _ nj]
  exact s.bare _ nj low

theorem Prefix.shrink (s : Prefix v C h ρ M B c d p) (_im : i ∈ M)
    (first : ∀ j ∈ M, j ≠ i → p i < p j)
    (bare : ∃ q, q ∉ C ∧ B i = {q}) : Available v C h ρ (M.erase i) := by
  refine ⟨B,c,d,p,s.deck,s.order,s.opt,fun j jm => s.low _ (mem_erase.mp jm).2,?_,?_⟩
  · intro j nj l lm
    obtain ⟨li,lm'⟩ := mem_erase.mp lm
    by_cases ji : j = i
    · subst j; exact first _ lm' li
    · exact s.early j (fun jm => nj (mem_erase.mpr ⟨ji,jm⟩)) _ lm'
  · intro j nj low
    by_cases ji : j = i
    · subst j; exact bare
    · exact s.bare j (fun jm => nj (mem_erase.mpr ⟨ji,jm⟩)) low

/-- A common physical prefix and the ability to promote *each* remaining
row with its very best currently feasible receipt being a pair. -/
structure Mobile (v : I → G → ℝ) (C : Finset G) (h : G)
    (ρ : I) (M : Finset I) (U : I → Finset G) : Prop where
  initial : ∃ c d p, Prefix v C h ρ M U c d p
  choose : ∀ i ∈ M, ∃ B c d p, First v C h ρ M U i B c d p

theorem mobile_exists (s : Deck v C h ρ B c d)
    (gen : ∀ i, Function.Injective (value v i)) :
    ∃ M U, Mobile v C h ρ M U := by
  classical
  obtain ⟨p,pr⟩ := priority_exists v C h
  obtain ⟨A,e,k,sa,o⟩ := optimise s pr
  let lows := univ.filter (fun i => ¬Top v C i h)
  have low (i : I) : i ∈ lows ↔ ¬Top v C i h := by simp [lows]
  have start : Available v C h ρ lows :=
    ⟨A,e,k,p,sa,pr,o,fun i => (low i).mp,fun i ni j hj =>
      pr.high _ _ (by_contra fun hi => ni ((low i).mpr hi)) ((low j).mp hj),
      fun i ni hi => (ni ((low i).mpr hi)).elim⟩
  let states := univ.filter (Available v C h ρ)
  obtain ⟨M,hm,least⟩ := exists_min_image states Finset.card
    ⟨lows,mem_filter.mpr ⟨mem_univ _,start⟩⟩
  obtain ⟨U,u,z,pp,su⟩ := (mem_filter.mp hm).2
  refine ⟨M,U,⟨u,z,pp,su⟩,?_⟩
  intro i im
  obtain ⟨V,u',z',p',sv,fix,first⟩ := su.promote gen im
  refine ⟨V,u',z',p',sv,im,fix,first,?_⟩
  rcases sv.deck.form _ (sv.ordinary im) with bare|⟨two,_⟩
  · have lower := least _ (mem_filter.mpr ⟨mem_univ _,sv.shrink im first bare⟩)
    have := card_erase_add_one im
    omega
  · exact two

theorem First.best (s : First v C h ρ M U i B c d p)
    (sa : Deck v C h ρ A e k) (fixed : Fixed M U A) :
    value v i (A i) ≤ value v i (B i) := by
  apply s.opt _ _ _ sa i
  intro j ji
  have out : j ∉ M := by
    intro jm
    have ne : j ≠ i := fun eq => ji.ne (congrArg p eq)
    exact (s.front _ jm ne).not_ge ji.le
  rw [fixed _ out,s.fixed _ out]

theorem First.best_eq (s : First v C h ρ M U i B c d p)
    (gen : ∀ i, Function.Injective (value v i)) (sa : Deck v C h ρ A e k)
    (fixed : Fixed M U A) (le : value v i (B i) ≤ value v i (A i)) :
    A i = B i := gen i (le_antisymm (s.best sa fixed) le)

theorem First.no_coattain (s : First v C h ρ M U i B c d p)
    (r : First v C h ρ M U j A e k p') (gen : ∀ i, Function.Injective (value v i))
    (gain : Bargain v C h ρ B j i) : B j ≠ A j := by
  intro eq
  obtain ⟨V,u,z,_,_,sv,_,_,weak,better,_⟩ := gain
  have same := s.toPrefix.moved gen sv s.mem weak
  have fix : Fixed M U V := fun l nl => (same l nl).trans (s.fixed l nl)
  exact better.not_ge (by rw [eq]; exact r.best sv fix)

theorem First.distinct_max (s : First v C h ρ M U i B c d p)
    (gen : ∀ i, Function.Injective (value v i)) (gain : Bargain v C h ρ B j i) :
    ∃ u ∈ M, u ≠ i ∧ ∃ g, Top v C i g ∧ ¬Top v C u g := by
  obtain ⟨V,_,_,u,g,sv,_,ui,weak,_,better,ti,tu⟩ := gain
  refine ⟨u,?_,ui,g,ti,tu⟩
  by_contra un
  have eq := s.toPrefix.moved gen sv s.mem weak _ un
  exact better.ne (congrArg (value v u) eq.symm)

theorem First.fixed_gain (s : First v C h ρ M U i B c d p)
    (gen : ∀ i, Function.Injective (value v i)) (sa : Deck v C h ρ A e k)
    (weak : ∀ j, j ≠ i → value v j (B j) ≤ value v j (A j)) : Fixed M U A :=
  fun j nj => (s.toPrefix.moved gen sa s.mem weak j nj).trans (s.fixed j nj)

theorem First.best_distinct (s : First v C h ρ M U i B c d p)
    (r : First v C h ρ M U j A e k p') (gen : ∀ i, Function.Injective (value v i))
    (ij : i ≠ j) (src : Source v ρ B i) : B i ≠ A j := by
  intro eq
  have paid := source_pays src (s.ordinary s.mem) j (s.ordinary r.mem)
  rw [eq] at paid
  have be := r.best_eq gen s.deck s.fixed paid
  obtain ⟨g,gi⟩ := card_pos.mp (show 0 < (B i).card by rw [s.pair]; decide)
  exact ij (s.deck.distinct gi (by rwa [be,← eq]))

end
#print axioms mobile_exists
#print axioms First.best
#print axioms First.no_coattain
#print axioms First.distinct_max
#print axioms First.best_distinct
end EFXNPlusFive.Homogeneous

