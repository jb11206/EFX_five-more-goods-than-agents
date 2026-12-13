import EFXNPlusFive.FreeFreightMoves

/-!
# Finite exterior menu, preserving every incumbent price

At most one offered packet may appear at a time. Different offers may
overlap each other. The primary packet and an offer can coexist only
when an actual pure good is omitted, in which case all exterior rows
must pay for that good.
-/
namespace EFXNPlusFive.FreeHole
open Finset

variable {I G : Type*} [DecidableEq G] {X : Finset I} {S D J : Finset G}
    {F : Finset (Finset G)} {R A : I → Finset G} {v : I → G → ℝ}

def Admits (X : Finset I) (S D : Finset G) (F : Finset (Finset G))
    (A : I → Finset G) : Prop :=
  Freight X S D A ∨ (∃ J ∈ F, Freight X S J A) ∨
    ∃ J ∈ F, ∃ g ∈ S, Tandem X (S.erase g) D J A

def Keeps (v : I → G → ℝ) (X : Finset I) (R A : I → Finset G) : Prop :=
  ∀ i ∉ X, value v i (R i) ≤ value v i (A i)

def Buys (v : I → G → ℝ) (X : Finset I) (A : I → Finset G) (J : Finset G) : Prop :=
  ∀ i ∉ X, value v i J ≤ value v i (A i)

theorem Keeps.gain (h : Keeps v X R A) (a : Freight X S D R)
    (generic : ∀ i, Function.Injective (value v i))
    (large : 2 ≤ J.card) (ne : D ≠ J) {i : I} (hi : i ∉ X) (ha : A i = J) :
    value v i (R i) < value v i J := by
  rw [← ha]
  apply lt_of_le_of_ne (h i hi)
  apply (generic i).ne
  rw [ha]
  obtain ⟨e,_,he,hb⟩ := a.owner
  by_cases hue : i = e
  · rwa [hue,he]
  obtain ⟨x,_,hx⟩ := hb i hi hue
  intro eq
  rw [← eq,hx,card_singleton] at large
  omega

omit [DecidableEq G] in
theorem Keeps.trans {B : I → Finset G} (h : Keeps v X R A) (k : Keeps v X A B) :
    Keeps v X R B := fun _ hi => (h _ hi).trans (k _ hi)

omit [DecidableEq G] in
theorem Keeps.buys (h : Keeps v X R A) (b : Buys v X R J) :
    Buys v X A J := fun _ hi => (b _ hi).trans (h _ hi)

variable [Fintype I] [DecidableEq I] [Fintype G]

theorem Freight.best (a : Freight X S D R)
    (hD : 2 ≤ D.card) (sep : Disjoint S D)
    (offers : ∀ J ∈ F, 2 ≤ J.card ∧ Disjoint S J ∧ Disjoint D J)
    (v : I → G → ℝ) :
    ∃ A, Keeps v X R A ∧
    ((Freight X S D A ∧ ∀ J ∈ F, Buys v X A J) ∨
     (∃ J ∈ F, Freight X S J A ∧ Buys v X A D) ∨
     (∃ J ∈ F, ∃ g ∈ S, Tandem X (S.erase g) D J A ∧ Buys v X A {g})) := by
  classical
  let menu := univ.filter (fun A => Admits X S D F A ∧ Keeps v X R A)
  let score := fun A : I → Finset G => ∑ i ∈ univ \ X, value v i (A i)
  have start : R ∈ menu := mem_filter.mpr ⟨mem_univ _,Or.inl a,fun _ _ => le_rfl⟩
  obtain ⟨A,hA,best⟩ := exists_max_image menu score ⟨R,start⟩
  obtain ⟨ad,keep⟩ := (mem_filter.mp hA).2
  have test {i : I} {U : Finset G} (hi : i ∉ X)
      (adm : Admits X S D F (Function.update A i U)) :
      value v i U ≤ value v i (A i) := by
    by_contra! hx
    let B := Function.update A i U
    have gain : value v i (A i) < value v i (B i) := by
      change _ < value v i (Function.update A i U i)
      rwa [Function.update_self]
    have weak (j : I) : value v j (A j) ≤ value v j (B j) := by
      by_cases h : j = i
      · subst j; exact gain.le
      change _ ≤ value v j (Function.update A i U j)
      rw [Function.update_of_ne h]
    have hb : B ∈ menu := mem_filter.mpr
      ⟨mem_univ _,adm,fun j hj => (keep j hj).trans (weak j)⟩
    exact (not_lt.mpr (best B hb)) (sum_lt_sum (fun j _ => weak j)
      ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,gain⟩)
  refine ⟨A,keep,?_⟩
  rcases ad with f | ⟨J,hJ,f⟩ | ⟨J,hJ,g,hg,f⟩
  · refine Or.inl ⟨f,?_⟩
    intro J hJ i hi
    obtain ⟨_,hs,hd⟩ := offers J hJ
    apply test hi
    obtain ⟨e,_,he,hb⟩ := f.owner
    by_cases h : i = e
    · exact Or.inr (Or.inl ⟨J,hJ,f.change hi (h ▸ he) hD sep hs⟩)
    obtain ⟨x,hx,hi'⟩ := hb i hi h
    exact Or.inr (Or.inr ⟨J,hJ,x,hx,
      (f.replace hi hD hi' (disjoint_union_right.mpr ⟨hs.symm,hd.symm⟩)).2⟩)
  · refine Or.inr (Or.inl ⟨J,hJ,f,?_⟩)
    intro i hi
    obtain ⟨h2,hs,hd⟩ := offers J hJ
    apply test hi
    obtain ⟨e,_,he,hb⟩ := f.owner
    by_cases h : i = e
    · exact Or.inl (f.change hi (h ▸ he) h2 hs sep)
    obtain ⟨x,hx,hi'⟩ := hb i hi h
    exact Or.inr (Or.inr ⟨J,hJ,x,hx,
      (f.replace hi h2 hi' (disjoint_union_right.mpr ⟨sep.symm,hd⟩)).2.swap⟩)
  · refine Or.inr (Or.inr ⟨J,hJ,g,hg,f,?_⟩)
    intro i hi
    obtain ⟨h2,hs,hd⟩ := offers J hJ
    apply test hi
    obtain ⟨e,_,r,_,_,he,hr,hb⟩ := f.owner
    by_cases hie : i = e
    · exact Or.inr (Or.inl ⟨J,hJ,f.close hg sep hs hd hi (hie ▸ he) hD⟩)
    by_cases hir : i = r
    · exact Or.inl (f.swap.close hg hs sep hd.symm hi (hir ▸ hr) h2)
    obtain ⟨x,hx,hi'⟩ := hb i hi hie hir
    exact Or.inr (Or.inr ⟨J,hJ,x,mem_of_mem_erase hx,f.relay hg sep hs hi hx hi'⟩)

theorem Freight.choose (a : Freight X S D R) (hD : 2 ≤ D.card)
    (sep : Disjoint S D)
    (offers : ∀ J ∈ F, 2 ≤ J.card ∧ Disjoint S J ∧ Disjoint D J)
    (nodrop : ∀ J ∈ F, ∀ g ∈ S, ∀ A, Keeps v X R A →
        Tandem X (S.erase g) D J A → Buys v X A {g} → False) :
    ∃ A, Keeps v X R A ∧ ((Freight X S D A ∧ ∀ J ∈ F, Buys v X A J) ∨
      ∃ J ∈ F, Freight X S J A ∧ Buys v X A D) := by
  obtain ⟨A,hA,h | h | ⟨J,hJ,g,hg,f,hb⟩⟩ := a.best hD sep offers v
  · exact ⟨A,hA,Or.inl h⟩
  · exact ⟨A,hA,Or.inr h⟩
  exact (nodrop J hJ g hg A hA f hb).elim

#print axioms Keeps.gain
#print axioms Freight.best
#print axioms Freight.choose
end EFXNPlusFive.FreeHole
