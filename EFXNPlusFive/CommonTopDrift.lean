import EFXNPlusFive.CommonTopTerminal

/-! Omission movements on the complement of the original T cone.
All permutations refer to actual rows, including all bare holders.
The hole is fixed during these comparisons. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {s : I}

def Home (v : I → G → ℝ) (O : I → Finset G) (t i : I) : Prop :=
  Walk (Arrow v O) t i

def Away (v : I → G → ℝ) (O : I → Finset G) (t : I)
    (A : I → Finset G) (i j : I) : Prop :=
  ¬ Home v O t i ∧ ¬ Home v O t j ∧ Arrow v A i j

def Fixed (v : I → G → ℝ) (O : I → Finset G) (t : I) (σ : Equiv.Perm I) : Prop :=
  ∀ i, Home v O t i → σ i = i

def Rise (v : I → G → ℝ) (A B : I → Finset G) : Prop :=
  ∀ i, value v i (A i) ≤ value v i (B i)

def Settled (v : I → G → ℝ) (O : I → Finset G) (t : I) (A : I → Finset G) : Prop :=
  Clear (Away v O t A)

def OuterSource (v : I → G → ℝ) (O : I → Finset G) (t : I)
    (A : I → Finset G) (s : I) : Prop :=
  ¬ Home v O t s ∧ ∀ i, ¬ Home v O t i → value v i (A s) ≤ value v i (A i)

def Reseat (v : I → G → ℝ) (O : I → Finset G) (t : I) (A : I → Finset G)
    (σ : Equiv.Perm I) : Prop :=
  Fixed v O t σ ∧ ∀ i, σ i = i ∨ Arrow v A i (σ i)

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem Fixed.trans (f : Fixed v O t σ) (l : Fixed v O t τ) :
    Fixed v O t (σ.trans τ) := by
  intro i hi
  change τ (σ i) = i
  rw [f i hi,l i hi]

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem Fixed.hole (f : Fixed v O t σ) : σ t = t := f _ .refl

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem Fixed.out (f : Fixed v O t σ) (hs : ¬ Home v O t s) : ¬ Home v O t (σ s) := by
  intro h'
  have eq : σ s = s := σ.injective (f _ h')
  exact hs (eq ▸ h')

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem Rise.trans (r : Rise v O A) (r' : Rise v A B) : Rise v O B :=
  fun i => (r i).trans (r' i)

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem Reseat.rise (f : Reseat v O t A σ) : Rise v A (A ∘ σ) := by
  intro i
  change value v i (A i) ≤ value v i (A (σ i))
  rcases f.2 i with e|h'
  · rw [e]
  exact le_of_lt h'

omit [DecidableEq G] [Fintype G] in
/-- Resolve cycles without trading away a tie at an unrelated row.
Every moved row is a strict original buyer of its resulting packet. -/
theorem settle (v : I → G → ℝ) (O : I → Finset G) (t : I) (A : I → Finset G) :
    ∃ σ : Equiv.Perm I, Reseat v O t A σ ∧ Settled v O t (A ∘ σ) := by
  classical
  let K := univ.filter (Reseat v O t A)
  have ok : Equiv.refl I ∈ K :=
    mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl,fun _ => Or.inl rfl⟩
  let money (σ : Equiv.Perm I) := ∑ i, value v i (A (σ i))
  obtain ⟨σ,f,top⟩ := exists_max_image K money ⟨_,ok⟩
  have pre := (mem_filter.mp f).2
  refine ⟨σ,pre,?_⟩
  apply clear_of_no_rotation
  intro τ jump good
  have pin : Fixed v O t τ := by
    intro i hi
    exact (jump i).resolve_right (fun away => away.1 hi)
  have adm : τ.trans σ ∈ K := by
    refine mem_filter.mpr ⟨mem_univ _,pin.trans pre.1,?_⟩
    intro i
    change σ (τ i) = i ∨ value v i (A i) < value v i (A (σ (τ i)))
    rcases jump i with f|h'
    · rw [f];exact pre.2 i
    exact Or.inr ((Reseat.rise pre i).trans_lt h'.2.2)
  apply (top _ adm).not_gt
  obtain ⟨i,hi⟩ := good
  apply sum_lt_sum _ ⟨i,mem_univ _,hi.2.2⟩
  intro j _
  change value v j (A (σ j)) ≤ value v j (A (σ (τ j)))
  rcases jump j with e|h'
  · rw [e]
  exact le_of_lt h'.2.2

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem away_back (hk : ¬ Home v O t k) (path : Walk (Away v O t A) s k) :
    ¬ Home v O t s := by
  induction path with
  | refl => exact hk
  | tail _ last ih => exact ih last.1

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem away_forward (hs : ¬ Home v O t s) (path : Walk (Away v O t A) s k) :
    ¬ Home v O t k := by
  cases path with
  | refl => exact hs
  | tail _ last => exact last.2.1

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem away_fixed (hk : ¬ Home v O t k) (path : Route (Away v O t A) s k τ) :
    Fixed v O t τ := by
  intro i hi
  exact (path.loose i (fun e => hk (e ▸ hi))).resolve_right (fun away => away.1 hi)

omit [DecidableEq I] [DecidableEq G] [Fintype G] in
theorem Settled.source (clear : Settled v O t A) (hk : ¬ Home v O t k) :
    ∃ s, OuterSource v O t A s ∧ Walk (Away v O t A) s k := by
  obtain ⟨s,src,path⟩ := source_path clear k
  have hs := away_back hk path
  exact ⟨s,⟨hs,fun i hi => le_of_not_gt (fun edge => src i ⟨hi,hs,edge⟩)⟩,path⟩

/-- Original receipts appear only for comparison; unchanged means
literal equality of packets, not equality of their prices. -/
def Advance (v : I → G → ℝ) (A B : I → Finset G) : Prop :=
  ∀ i, B i = A i ∨ value v i (A i) < value v i (B i)

def Whole (v : I → G → ℝ) (A : I → Finset G) (P : Finset G) : Prop :=
  ∀ i, value v i P ≤ value v i (A i)

def Still (v : I → G → ℝ) (O : I → Finset G) (t : I) (A : I → Finset G) : Prop :=
  ∀ i, Home v O t i → A i = O i

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem Advance.rise (a : Advance v A B) : Rise v A B := by
  intro i
  rcases a i with he|he
  · rw [he]
  exact he.le

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem Advance.trans (a : Advance v O A) (b : Advance v A B) : Advance v O B := by
  intro i
  rcases b i with e|h'
  · rw [e];exact a i
  exact Or.inr ((a.rise i).trans_lt h')

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem Whole.up (w : Whole v A P) (r : Rise v A B) : Whole v B P :=
  fun i => (w i).trans (r i)

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem Reseat.more (f : Reseat v O t A σ) : Advance v A (A ∘ σ) := by
  intro i
  rcases f.2 i with e|h'
  · exact Or.inl (congrArg A e)
  exact Or.inr h'

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem OuterSource.release (src : OuterSource v O t A s)
    (home : ∀ i, Home v O t i → value v i (A s) ≤ value v i (A i)) :
    Whole v A (A s) := by
  intro i
  by_cases hi : Home v O t i
  · exact home _ hi
  exact src.2 _ hi

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem OuterSource.old_bare (src : OuterSource v O t A s)
    (same : Still v O t A) (outside : ¬ Home v O t j) (slot : A s = O j) :
    Whole v A (A s) := by
  apply src.release
  intro i hi
  rw [slot,same _ hi]
  exact le_of_not_gt (fun gt => outside (Relation.ReflTransGen.tail hi gt))

/-- The single released slot s is replaced by P and thereafter all
labels may be permuted in the moving part only. -/
structure Slide (v : I → G → ℝ) (O : I → Finset G) (t : I)
    (A B : I → Finset G) (s : I) (P : Finset G) : Prop where
  source : ¬ Home v O t s
  route : ∃ σ : Equiv.Perm I, Fixed v O t σ ∧ B = Function.update A s P ∘ σ
  better : Advance v A B
  improved : ∃ i, value v i (A i) < value v i (B i)
  stable : Settled v O t B

omit [DecidableEq G] [Fintype I] [Fintype G] in
theorem Slide.rest (act : Slide v O t A B s P) (hA : Still v O t A) :
    Still v O t B := by
  obtain ⟨σ,pin,rfl⟩ := act.route
  intro i hi
  simp only [Function.comp_apply,pin i hi,Function.update_of_ne
    (show i ≠ s from fun e => act.source (e ▸ hi)),hA i hi]

omit [DecidableEq G] [Fintype G] in
theorem give (clear : Settled v O t A) (path : Walk (Away v O t A) s k)
    (hk : ¬ Home v O t k) (buy : value v k (A k) < value v k P) :
    ∃ B, Slide v O t A B s P := by
  obtain ⟨τ,rt⟩ := route clear path
  let D := Function.update A s P ∘ τ
  have got : D k = P := by simp [D,rt.endslot]
  have go : Advance v A D := by
    intro i
    by_cases ik : i = k
    · subst i;rw [got];exact Or.inr buy
    have ns : τ i ≠ s := fun e => ik (τ.injective (e.trans rt.endslot.symm))
    simp only [D,Function.comp_apply,Function.update_of_ne ns]
    rcases rt.loose i ik with e|e
    · exact Or.inl (congrArg A e)
    exact Or.inr e.2.2
  obtain ⟨ρ,rr,clr⟩ := settle v O t D
  exact ⟨D ∘ ρ,away_back hk path,⟨ρ.trans τ,rr.1.trans (away_fixed hk rt),rfl⟩,
    go.trans rr.more,⟨k,(show value v k (A k) < value v k (D k) by rw [got];exact buy).trans_le
      (rr.rise k)⟩,clr⟩

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem settled_start (clear : Clear (Arrow v O)) (t : I) : Settled v O t O := by
  intro S ne
  obtain ⟨j,hj,src⟩ := clear S ne
  exact ⟨j,hj,fun i hi edge => src i hi edge.2.2⟩

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem old_path (path : Walk (Arrow v O) s k) (hk : ¬ Home v O t k) :
    Walk (Away v O t O) s k := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    have hn : ¬ Home v O t _ := fun h => hk (Relation.ReflTransGen.tail h edge)
    exact (ih hn).tail ⟨hn,hk,edge⟩

omit [DecidableEq G] [Fintype G] in
theorem launch (clear : Settled v O t A)
    (off : ∀ i, Home v O t i → value v i P ≤ value v i (A i))
    (bid : ¬ Whole v A P) :
    ∃ s k B, OuterSource v O t A s ∧ Walk (Away v O t A) s k ∧
      value v k (A k) < value v k P ∧ Slide v O t A B s P := by
  unfold Whole at bid
  push Not at bid
  obtain ⟨k,buy⟩ := bid
  have hk : ¬ Home v O t k := fun h => (off k h).not_gt buy
  obtain ⟨s,src,path⟩ := clear.source hk
  obtain ⟨B,step⟩ := give clear path hk buy
  exact ⟨s,k,B,src,path,buy,step⟩

#print axioms give
#print axioms launch

end
end EFXNPlusFive.CommonTopMenu
