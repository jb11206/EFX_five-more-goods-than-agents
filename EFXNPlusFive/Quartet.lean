import EFXNPlusFive.Core
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Quartet
open Finset
open scoped BigOperators
noncomputable section
variable {I G : Type*}

/-! Simple paths represented by actual permutations of packet slots. -/
section Paths
variable [Fintype I] {R : I → I → Prop}

abbrev Walk (R : I → I → Prop) := Relation.ReflTransGen R

def Clear (R : I → I → Prop) : Prop :=
  ∀ S : Finset I, S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, ¬ R j i

theorem clear_of_no_rotation
    (no : ∀ σ : Equiv.Perm I, (∀ i, σ i = i ∨ R i (σ i)) →
      (∃ i, R i (σ i)) → False) : Clear R := by
  classical
  intro S hS
  by_contra hh
  push Not at hh
  let good : Finset I → Prop :=
    fun A => A.Nonempty ∧ ∀ i ∈ A, ∃ j ∈ A, R j i
  let L := S.powerset.filter good
  have sL : S ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hS, hh⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image L Finset.card ⟨S,sL⟩
  obtain ⟨aS,ha,hin⟩ := mem_filter.mp hA
  let f := fun i : I => if hi : i ∈ A then (hin i hi).choose else i
  have hf (i : I) (hi : i ∈ A) : f i ∈ A ∧ R (f i) i := by
    simp only [f, dite_eq_left hi]
    exact (hin i hi).choose_spec
  have sub : A.image f ⊆ A := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (hf i hi).1
  have hL : A.image f ∈ L := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (sub.trans (mem_powerset.mp aS)),
        ha.image f, ?_⟩
    intro i hi
    exact ⟨f i,mem_image_of_mem f (sub hi),(hf i (sub hi)).2⟩
  have eq := eq_of_subset_of_card_le sub (hmin _ hL)
  have sur : Function.Surjective f := by
    intro i
    by_cases hi : i ∈ A
    · obtain ⟨j,_,hj⟩ := mem_image.mp (show i ∈ A.image f by rwa [eq])
      exact ⟨j,hj⟩
    · exact ⟨i, by simp [f,hi]⟩
  let e := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  apply no e.symm
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Equiv.symm_apply_apply]
    by_cases hj : j ∈ A
    · exact Or.inr (hf j hj).2
    · left
      change j = f j
      simp [f,hj]
  · obtain ⟨i,hi⟩ := ha
    exact ⟨e i, by rw [Equiv.symm_apply_apply]; exact (hf i hi).2⟩

theorem source_path (clr : Clear R) (t : I) :
    ∃ r, (∀ j, ¬ R j r) ∧ Walk R r t := by
  classical
  let S := univ.filter (fun i => Walk R i t)
  have ht : t ∈ S := mem_filter.mpr ⟨mem_univ _, .refl⟩
  obtain ⟨r,hr,hno⟩ := clr S ⟨t,ht⟩
  have rt := (mem_filter.mp hr).2
  refine ⟨r,?_,rt⟩
  exact fun j hj => hno j (mem_filter.mpr ⟨mem_univ _, .head hj rt⟩) hj

theorem no_loop (clr : Clear R) {r t : I} (p : Walk R r t) (back : R t r) : False := by
  classical
  let S := univ.filter (fun i => Walk R r i ∧ Walk R i t)
  have ht : t ∈ S := mem_filter.mpr ⟨mem_univ _, p, .refl⟩
  obtain ⟨i,hi,hi'⟩ := clr S ⟨t,ht⟩
  obtain ⟨ri,it⟩ := (mem_filter.mp hi).2
  cases ri with
  | refl => exact hi' _ ht back
  | @tail j _ rj ji =>
    exact hi' j (mem_filter.mpr ⟨mem_univ _,rj,.head ji it⟩) ji

structure Route (R : I → I → Prop) (r t : I) (p : Equiv.Perm I) : Prop where
  endslot : p t = r
  loose : ∀ i, i ≠ t → p i = i ∨ R i (p i)
  along : ∀ i, p i ≠ i → Walk R r i ∧ Walk R i t

theorem route (clr : Clear R) {r t : I} (path : Walk R r t) :
    ∃ p : Equiv.Perm I, Route R r t p := by
  classical
  induction path with
  | refl =>
    exact ⟨Equiv.refl _,rfl,fun _ _ => Or.inl rfl,fun _ hi => (hi rfl).elim⟩
  | @tail b c rb bc ih =>
    obtain ⟨p,hp⟩ := ih
    have nb : b ≠ c := fun he => no_loop clr .refl (he ▸ bc : R c c)
    have fix : p c = c := by
      by_contra h
      exact no_loop clr (hp.along c h).2 bc
    let q := (Equiv.swap b c).trans p
    have eqb : q b = c := by simp [q,fix]
    have eqc : q c = r := by simp [q,hp.endslot]
    have eq (i) (ib : i ≠ b) (ic : i ≠ c) : q i = p i := by
      simp [q,Equiv.swap_apply_of_ne_of_ne ib ic]
    refine ⟨q,eqc,?_,?_⟩
    · intro i ic
      by_cases ib : i = b
      · subst i
        rw [eqb]
        exact Or.inr bc
      rw [eq i ib ic]
      exact hp.loose i ib
    · intro i h
      by_cases ib : i = b
      · subst i; exact ⟨rb,.single bc⟩
      by_cases ic : i = c
      · subst i; exact ⟨rb.tail bc,.refl⟩
      rw [eq i ib ic] at h
      exact ⟨(hp.along i h).1,(hp.along i h).2.tail bc⟩

theorem join_routes (clr : Clear R) {a b t u : I} (at' : Walk R a t) (bu : Walk R b u)
    (sep : ¬ Walk R b t) :
    ∃ p : Equiv.Perm I, p t = a ∧ p u = b ∧
      ∀ i, i ≠ t → i ≠ u → p i = i ∨ R i (p i) := by
  classical
  obtain ⟨p,hp⟩ := route clr at'
  obtain ⟨q,hq⟩ := route clr bu
  have ft : q t = t := by
    by_contra hn
    exact sep (hq.along _ hn).1
  have fb : p b = b := by
    by_contra hn
    exact sep (hp.along _ hn).2
  refine ⟨q.trans p, by simp [ft,hp.endslot], by simp [hq.endslot,fb], ?_⟩
  intro i it iu
  change p (q i) = i ∨ R i (p (q i))
  rcases hq.loose i iu with h|h
  · rw [h]; exact hp.loose i it
  have ne : q i ≠ i := by
    intro e
    rw [e] at h
    exact no_loop clr .refl h
  have fix : p (q i) = q i := by
    by_contra hn
    have hq' : q (q i) ≠ q i := fun e => ne (q.injective e)
    exact sep ((hq.along _ hq').1.trans (hp.along _ hn).2)
  rw [fix]
  exact Or.inr h

end Paths

/-! Physical inventory, expressed as a separate multiplicity equation for every label. -/
section Inventory
variable [Fintype I] [DecidableEq G]

def bit (a x : G) : ℕ := if x = a then 1 else 0

def mark (P : Finset G) (x : G) : ℕ := if x ∈ P then 1 else 0

def count (B : I → Finset G) (x : G) := ∑ i, mark (B i) x

theorem mark_insert {a : G} {P : Finset G} (ha : a ∉ P) (x : G) :
    mark (insert a P) x = bit a x + mark P x := by
  by_cases h : x = a
  · subst x; simp [mark,bit,ha]
  · simp [mark,bit,h]

@[simp] theorem mark_one (a x : G) : mark {a} x = bit a x := by
  simp [mark,bit]

theorem mark_two {a b : G} (ne : a ≠ b) (x : G) :
    mark {a,b} x = bit a x + bit b x := by
  rw [mark_insert (by simpa using ne),mark_one]

theorem count_perm (B : I → Finset G) (p : Equiv.Perm I) (x : G) :
    count (B ∘ p) x = count B x := Equiv.sum_comp p (fun i => mark (B i) x)

theorem count_up [DecidableEq I] (B : I → Finset G) (i : I) (P : Finset G) (x : G) :
    count (Function.update B i P) x + mark (B i) x = count B x + mark P x := by
  have e : (∑ j ∈ univ.erase i, mark (Function.update B i P j) x) =
      ∑ j ∈ univ.erase i, mark (B j) x := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold count
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => mark (B j) x) (mem_univ i)]
  rw [e,Function.update_self]
  omega

theorem own_le (B : I → Finset G) (i : I) (x : G) : mark (B i) x ≤ count B x :=
  Finset.single_le_sum (f := fun j => mark (B j) x) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem unique_of_count {B : I → Finset G} {x : G} (hc : count B x ≤ 1)
    {i j : I} (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
  classical
  by_contra ne
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (s := ({i,j} : Finset I)) (t := univ) (f := fun j => mark (B j) x)
    (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair ne] at h
  change mark (B i) x + mark (B j) x ≤ count B x at h
  have h1 : mark (B i) x = 1 := ite_eq_left hi
  have h2 : mark (B j) x = 1 := ite_eq_left hj
  omega

theorem finish [Fintype G] (v : I → G → ℝ) (B : I → Finset G)
    (inv : ∀ x, count B x = 1) (efx : LiteralEFX v B) : ∃ a : OwnerMap I G, IsEFX v a := by
  apply exists_efx_of_bundles v B _ _ efx
  · intro x
    by_contra! hn
    have : count B x = 0 := by simp [count,mark,hn]
    exact zero_ne_one (this.symm.trans (inv x))
  · intro i j x hi hj
    exact unique_of_count (inv x).le hi hj

end Inventory

/-! The support cut and explicit finite deletion tests. -/
section Physical
variable [DecidableEq G]

structure Market (v : I → G → ℝ) where
  C : Finset G
  K : Finset G
  h : G
  g : G
  hg : h ≠ g
  hm : h ∈ C
  gm : g ∈ C
  nonneg : ∀ i x, 0 ≤ v i x
  top : ∀ i x, x ∈ C → v i x ≤ max (v i h) (v i g)
  scarce : ∀ i c t, c ∈ C → c ≠ h → c ≠ g → c ∉ K →
    t ∈ C → t ≠ h → t ≠ g → c ≠ t → v i c + v i t < max (v i h) (v i g)

variable {v : I → G → ℝ} (m : Market v)

def Market.F (m : Market v) (i : I) : ℝ := max (v i m.h) (v i m.g)

structure Low (m : Market v) (x : G) : Prop where
  active : x ∈ m.C
  nh : x ≠ m.h
  ng : x ≠ m.g

structure Pad (m : Market v) (x : G) : Prop extends Low m x where
  outside : x ∉ m.K

inductive Seat (m : Market v) : Finset G → Prop
  | bare {s : G} : s ∉ m.C → Seat m {s}
  | pair {a b : G} : Low m a → Low m b → a ≠ b → Seat m {a,b}
  | special {z : G} : Pad m z → Seat m {m.g,z}

def Safe (v : I → G → ℝ) (u : I → ℝ) (P : Finset G) : Prop :=
  ∀ i x, x ∈ P → value v i (P.erase x) ≤ u i

@[simp] theorem v_one (v : I → G → ℝ) (i : I) (x : G) :
    value v i {x} = v i x := by simp [value]

theorem v_two (v : I → G → ℝ) (i : I) {x y : G} (n : x ≠ y) :
    value v i {x,y} = v i x + v i y := Finset.sum_pair n

theorem v_mono (v : I → G → ℝ) (nn : ∀ i x, 0 ≤ v i x) (i : I)
    {P Q : Finset G} (sub : P ⊆ Q) : value v i P ≤ value v i Q :=
  sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nn i x)

theorem atom_le {m : Market v} {x : G} {i : I} {u : ℝ}
    (h : m.F i ≤ u) (hx : x ∈ m.C) : v i x ≤ u := (m.top i x hx).trans h

theorem safe_one {u : I → ℝ} (f : ∀ i, m.F i ≤ u i) (s : G) : Safe v u {s} := by
  intro i x hx
  simp only [mem_singleton] at hx
  subst x
  simpa [value] using (m.nonneg i m.h).trans (atom_le (f i) m.hm)

theorem safe_two {u : I → ℝ} {a b : G} (ab : a ≠ b)
    (ha : ∀ i, v i a ≤ u i) (hb : ∀ i, v i b ≤ u i) : Safe v u {a,b} := by
  intro i x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl|rfl
  · simpa [ab] using hb i
  · simpa [erase_insert_of_ne ab] using ha i

theorem safe_cc {u : I → ℝ} (f : ∀ i, m.F i ≤ u i) {a b : G}
    (ha : a ∈ m.C) (hb : b ∈ m.C) (ab : a ≠ b) : Safe v u {a,b} :=
  safe_two ab (fun i => atom_le (f i) ha) (fun i => atom_le (f i) hb)

theorem safe_seat {u : I → ℝ} (f : ∀ i, m.F i ≤ u i) {P : Finset G}
    (q : Seat m P) : Safe v u P := by
  cases q with
  | bare => exact safe_one m f _
  | pair a b ab => exact safe_cc m f a.active b.active ab
  | special z => exact safe_cc m f m.gm z.active z.ng.symm

theorem safe_three {u : I → ℝ} {a b c : G}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hab : ∀ i, value v i {a,b} ≤ u i)
    (hac : ∀ i, value v i {a,c} ≤ u i)
    (hbc : ∀ i, value v i {b,c} ≤ u i) : Safe v u {a,b,c} := by
  intro i x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · simpa [ab,ac] using hbc i
  · simpa [erase_insert_of_ne ab,bc] using hac i
  · simpa [erase_insert_of_ne ac,erase_insert_of_ne bc] using hab i

theorem low_paid {u : I → ℝ} (f : ∀ i, m.F i ≤ u i)
    {a b : G} (ha : Low m a) (hb : Pad m b) (n : a ≠ b) (i : I) :
    value v i {a,b} ≤ u i := by
  rw [v_two v i n,add_comm]
  exact (m.scarce i b a hb.active hb.nh hb.ng hb.outside
    ha.active ha.nh ha.ng n.symm).le.trans (f i)

theorem safe_low {u : I → ℝ} (f : ∀ i, m.F i ≤ u i)
    {a b c : G} (ha : Low m a) (hb : Low m b) (hc : Pad m c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (paid : ∀ i, value v i {a,b} ≤ u i) : Safe v u {a,b,c} :=
  safe_three ab ac bc paid (low_paid m f ha hc ac) (low_paid m f hb hc bc)
end Physical

/-! A Pareto maximum among actual paid reserve placements. -/
section Reserved
variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {m : Market v} {ρ : I} {B : I → Finset G} {c d : G}

structure Ready (m : Market v) (ρ : I) (B : I → Finset G) (c d : G) : Prop where
  peak : m.F ρ = v ρ m.h
  fix : B ρ = {m.h}
  pc : Pad m c
  pd : Pad m d
  cd : c ≠ d
  paid : ∀ i, m.F i ≤ value v i (B i)
  stock : ∀ x, count B x + bit c x + bit d x = 1
  form : ∀ i, i ≠ ρ → Seat m (B i)

def Opt (m : Market v) (ρ : I) (B : I → Finset G) : Prop :=
  ∀ (B' : I → Finset G) e f, Ready m ρ B' e f →
    (∀ i, value v i (B i) ≤ value v i (B' i)) →
    (∃ i, value v i (B i) < value v i (B' i)) → False

theorem choose_opt (start : Ready m ρ B c d) :
    ∃ (A : I → Finset G) (e f : G), Ready m ρ A e f ∧ Opt m ρ A := by
  classical
  let good (A : I → Finset G) := ∃ e f, Ready m ρ A e f
  let L := univ.filter good
  have mem : B ∈ L := mem_filter.mpr ⟨mem_univ _, c,d,start⟩
  obtain ⟨A,hA,hmax⟩ :=
    exists_max_image L (fun P => ∑ i, value v i (P i)) ⟨B,mem⟩
  obtain ⟨e,f,ok⟩ := (mem_filter.mp hA).2
  refine ⟨A,e,f,ok,?_⟩
  intro P e' f' U nloss gain
  apply not_lt.mpr (hmax P (mem_filter.mpr ⟨mem_univ _,e',f',U⟩))
  obtain ⟨i,hi⟩ := gain
  exact sum_lt_sum (fun j _ => nloss j) ⟨i,mem_univ _,hi⟩

theorem Ready.flip (s : Ready m ρ B c d) : Ready m ρ B d c where
  peak := s.peak
  fix := s.fix
  pc := s.pd
  pd := s.pc
  cd := s.cd.symm
  paid := s.paid
  stock x := by have := s.stock x; omega
  form := s.form

theorem Ready.free (s : Ready m ρ B c d) (i : I) : c ∉ B i := by
  intro h
  have one : mark (B i) c = 1 := ite_eq_left h
  have z := s.stock c
  have b : bit c c = 1 := by simp [bit]
  have := own_le B i c
  omega

theorem Ready.distinct (s : Ready m ρ B c d) {i j : I} {x : G}
    (pi : x ∈ B i) (pj : x ∈ B j) : i = j := by
  apply unique_of_count _ pi pj
  have := s.stock x
  omega

def Edge (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (i j : I) : Prop :=
  i ≠ ρ ∧ j ≠ ρ ∧ value v i (B i) < value v i (B j)

def Source (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (a : I) : Prop :=
  ∀ i, ¬ Edge v ρ B i a

theorem source_pays {a : I} (src : Source v ρ B a) (an : a ≠ ρ) (i : I) (hi : i ≠ ρ) :
    value v i (B a) ≤ value v i (B i) :=
  le_of_not_gt (fun h => src i ⟨hi,an,h⟩)

theorem noLoss {i j : I} (h : j = i ∨ Edge v ρ B i j) :
    value v i (B i) ≤ value v i (B j) := by
  rcases h with rfl | e
  · exact le_rfl
  · exact e.2.2.le

theorem clear_edge (s : Ready m ρ B c d) (o : Opt m ρ B) : Clear (Edge v ρ B) := by
  apply clear_of_no_rotation
  intro p step gain
  have fix : p ρ = ρ := (step ρ).resolve_right (fun e => e.1 rfl)
  have loss (i) : value v i (B i) ≤ value v i ((B ∘ p) i) := noLoss (step i)
  refine o (B ∘ p) c d ?_ loss ?_
  · exact ⟨s.peak,by simp [fix,s.fix],s.pc,s.pd,s.cd,
      fun i => (s.paid i).trans (loss i),
      fun x => by rw [count_perm]; exact s.stock x,
      fun i hi => s.form _ (fun e => hi (p.injective (e.trans fix.symm)))⟩
  · obtain ⟨i,e⟩ := gain
    exact ⟨i,e.2.2⟩

theorem ordinary_origin {t : I} (clr : Clear (Edge v ρ B)) (ht : t ≠ ρ) :
    ∃ a, a ≠ ρ ∧ Source v ρ B a ∧ Walk (Edge v ρ B) a t := by
  obtain ⟨a,ha,at'⟩ := source_path clr t
  refine ⟨a,?_,ha,at'⟩
  have ht' : ∀ i, Walk (Edge v ρ B) a i → i ≠ ρ → a ≠ ρ := by
    intro i w
    induction w with
    | refl => exact id
    | tail _ e ih => exact fun _ => ih e.1
  exact ht' _ at' ht

theorem no_self_path (s : Ready m ρ B c d) (o : Opt m ρ B)
    {b t : I} {y : G} (bn : b ≠ ρ) (tn : t ≠ ρ)
    (q : B b = {m.g,y}) (py : Pad m y)
    (want : value v t (B t) < value v t {m.g,c}) :
    ¬ Walk (Edge v ρ B) b t := by
  intro path
  obtain ⟨p,hp⟩ := route (clear_edge s o) path
  have fix := (hp.loose ρ tn.symm).resolve_right (fun e => e.1 rfl)
  let L := Function.update B b ({m.g,c} : Finset G)
  let N := L ∘ p
  have nt : N t = {m.g,c} := by simp [N,L,hp.endslot]
  have loss (i) : value v i (B i) ≤ value v i (N i) := by
    by_cases it : i = t
    · subst i; rw [nt]; exact want.le
    have ne : p i ≠ b := fun e => it (p.injective (e.trans hp.endslot.symm))
    change value v i (B i) ≤ value v i (Function.update B b {m.g,c} (p i))
    rw [Function.update_of_ne ne]
    exact noLoss (hp.loose i it)
  have yd : y ≠ d := by
    intro e
    exact s.flip.free b (by simp [q,← e])
  apply o N y d _ loss ⟨t, by rw [nt]; exact want⟩
  refine ⟨s.peak,by simp [N,L,fix,bn.symm,s.fix],py,s.pd,yd,
    fun i => (s.paid i).trans (loss i),?_,?_⟩
  · intro x
    have ch := count_up B b {m.g,c} x
    rw [q,mark_two py.ng.symm,mark_two s.pc.ng.symm] at ch
    change count (L ∘ p) x + bit y x + bit d x = 1
    rw [count_perm]
    change count L x + _ = _ at ch
    have := s.stock x
    omega
  · intro i hi
    by_cases it : i = t
    · subst i; rw [nt]; exact .special s.pc
    have ne : p i ≠ b := fun e => it (p.injective (e.trans hp.endslot.symm))
    change Seat m (Function.update B b {m.g,c} (p i))
    rw [Function.update_of_ne ne]
    exact s.form _ (fun e => hi (p.injective (e.trans fix.symm)))

end Reserved

/-! Verified physical remounts. A route changes who owns each slot; the
    inventory is checked separately before the permutation. -/
section Moves
variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {m : Market v} {ρ : I} {B : I → Finset G} {c d : G}

def cost (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (R : Finset G) (i : I) : ℝ :=
  if i = ρ then value v ρ R else value v i (B i)

theorem Ready.budget (s : Ready m ρ B c d)
    {R : Finset G} (hr : m.F ρ ≤ value v ρ R) (i : I) :
    m.F i ≤ cost v ρ B R i := by
  by_cases hi : i = ρ
  · subst i; simpa [cost] using hr
  · simpa [cost,hi] using s.paid i

theorem lift_cost {R P : Finset G} (hs : value v ρ P ≤ value v ρ R)
    (lo : ∀ i, i ≠ ρ → value v i P ≤ value v i (B i)) (i : I) :
    value v i P ≤ cost v ρ B R i := by
  by_cases hi : i = ρ
  · subst i; simpa [cost] using hs
  · simpa [cost,hi] using lo i hi

theorem source_cost {R : Finset G} {a : I} (an : a ≠ ρ)
    (src : Source v ρ B a) (hs : value v ρ (B a) ≤ value v ρ R) (i : I) :
    value v i (B a) ≤ cost v ρ B R i := lift_cost hs (source_pays src an) i

theorem enact (ρ : I) (B T : I → Finset G) (p : Equiv.Perm I) (R : Finset G)
    (inv : ∀ x, count T x = 1)
    (paid : ∀ i, cost v ρ B R i ≤ value v i (T (p i)))
    (heads : ∀ j, Safe v (cost v ρ B R) (T j)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  refine finish v (T ∘ p) (fun x => by rw [count_perm]; exact inv x) ?_
  intro i j x hx
  exact (heads (p j) i x hx).trans (paid i)

theorem fill0 (s : Ready m ρ B c d)
    {R : Finset G} (hr : m.F ρ ≤ value v ρ R)
    (balance : ∀ x, mark R x = bit m.h x + bit c x + bit d x)
    (head : Safe v (cost v ρ B R) R) : ∃ a : OwnerMap I G, IsEFX v a := by
  let T := Function.update B ρ R
  apply enact ρ B T (Equiv.refl I) R
  · intro x
    have ch := count_up B ρ R x
    rw [s.fix,mark_one,balance] at ch
    change count T x + _ = _ at ch
    have := s.stock x
    omega
  · intro i
    by_cases e : i = ρ
    · subst i; simp [cost,T]
    · simp [cost,T,e]
  · intro j
    by_cases e : j = ρ
    · subst j; simpa [T] using head
    · simpa [T,e] using safe_seat m (s.budget hr) (s.form _ e)

theorem fill1 (s : Ready m ρ B c d) (clr : Clear (Edge v ρ B))
    {a t : I} (an : a ≠ ρ) (tn : t ≠ ρ) (path : Walk (Edge v ρ B) a t)
    {R P : Finset G} (hr : m.F ρ ≤ value v ρ R)
    (win : value v t (B t) ≤ value v t P)
    (balance : ∀ x, mark R x + mark P x = bit m.h x + mark (B a) x + bit c x + bit d x)
    (headR : Safe v (cost v ρ B R) R) (headP : Safe v (cost v ρ B R) P) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  obtain ⟨p,hp⟩ := route clr path
  have fix := (hp.loose ρ tn.symm).resolve_right (fun e => e.1 rfl)
  let L := Function.update B a P
  let T := Function.update L ρ R
  apply enact ρ B T p R
  · intro x
    have c₁ := count_up B a P x
    have c₂ := count_up L ρ R x
    change count L x + _ = _ at c₁
    change count T x + _ = _ at c₂
    have lρ : L ρ = {m.h} := by simp [L,an.symm,s.fix]
    rw [lρ,mark_one] at c₂
    have := s.stock x
    have := balance x
    omega
  · intro i
    by_cases e : i = ρ
    · subst i; simp [cost,T,fix]
    have e' : p i ≠ ρ := fun h => e (p.injective (h.trans fix.symm))
    simp only [cost,ite_eq_right e,T,Function.update_of_ne e']
    by_cases it : i = t
    · subst i; simpa [L,hp.endslot] using win
    have na : p i ≠ a := fun h => it (p.injective (h.trans hp.endslot.symm))
    simpa [L,na] using noLoss (hp.loose i it)
  · intro i
    by_cases e : i = ρ
    · subst i; simpa [T] using headR
    by_cases h : i = a
    · subst i; simpa [T,L,an] using headP
    simpa [T,L,e,h] using safe_seat m (s.budget hr) (s.form i e)

theorem fill2 (s : Ready m ρ B c d) (clr : Clear (Edge v ρ B))
    {a b t u : I} (an : a ≠ ρ) (bn : b ≠ ρ) (tn : t ≠ ρ) (un : u ≠ ρ)
    (at' : Walk (Edge v ρ B) a t) (bu : Walk (Edge v ρ B) b u)
    (sep : ¬ Walk (Edge v ρ B) b t)
    {R P Q : Finset G} (hr : m.F ρ ≤ value v ρ R)
    (wp : value v t (B t) ≤ value v t P) (wq : value v u (B u) ≤ value v u Q)
    (balance : ∀ x, mark R x + mark P x + mark Q x =
      bit m.h x + mark (B a) x + mark (B b) x + bit c x + bit d x)
    (headR : Safe v (cost v ρ B R) R) (headP : Safe v (cost v ρ B R) P)
    (headQ : Safe v (cost v ρ B R) Q) : ∃ a : OwnerMap I G, IsEFX v a := by
  obtain ⟨p,pt,pu,step⟩ := join_routes clr at' bu sep
  have fix := (step ρ tn.symm un.symm).resolve_right (fun e => e.1 rfl)
  have ab : a ≠ b := fun e => sep (e ▸ at')
  let L := Function.update B a P
  let J := Function.update L b Q
  let T := Function.update J ρ R
  apply enact ρ B T p R
  · intro x
    have c₁ := count_up B a P x
    have c₂ := count_up L b Q x
    have c₃ := count_up J ρ R x
    change count L x + _ = _ at c₁
    change count J x + _ = _ at c₂
    change count T x + _ = _ at c₃
    have lb : L b = B b := by simp [L,ab.symm]
    have jρ : J ρ = {m.h} := by simp [J,L,an.symm,bn.symm,s.fix]
    rw [lb] at c₂
    rw [jρ,mark_one] at c₃
    have := s.stock x
    have := balance x
    omega
  · intro i
    by_cases e : i = ρ
    · subst i; simp [cost,T,fix]
    have e' : p i ≠ ρ := fun h => e (p.injective (h.trans fix.symm))
    simp only [cost,ite_eq_right e,T,Function.update_of_ne e']
    by_cases it : i = t
    · subst i; simpa [J,L,pt,ab] using wp
    by_cases iu : i = u
    · subst i; simpa [J,pu] using wq
    have na : p i ≠ a := fun h => it (p.injective (h.trans pt.symm))
    have nb : p i ≠ b := fun h => iu (p.injective (h.trans pu.symm))
    simpa [J,L,na,nb] using noLoss (step i it iu)
  · intro i
    by_cases e : i = ρ
    · subst i; simpa [T] using headR
    by_cases h : i = a
    · subst i; simpa [T,L,J,an,ab] using headP
    by_cases k : i = b
    · subst i; simpa [T,J,bn] using headQ
    simpa [T,L,J,e,h,k] using safe_seat m (s.budget hr) (s.form i e)

end Moves

section Endgame
variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {m : Market v} {ρ : I} {B : I → Finset G} {c d : G}
variable {b u a t : I} {x y z q : G}

def Done (v : I → G → ℝ) :=
  ∃ a : OwnerMap I G, IsEFX v a

theorem mark_three {x y z : G} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (w : G) :
    mark {x,y,z} w = bit x w + bit y w + bit z w := by
  rw [mark_insert (by simp [xy,xz]),mark_two yz,add_assoc]

theorem packed_le (m : Market v) (i : I) {P : Finset G} {x : G} (hx : x ∈ P) :
    v i x ≤ value v i P := by
  simpa using v_mono v m.nonneg i (singleton_subset_iff.mpr hx)

theorem Ready.cover (s : Ready m ρ B c d) {R : Finset G} (h : m.h ∈ R) :
    m.F ρ ≤ value v ρ R := by
  rw [s.peak]; exact packed_le m ρ h

theorem Ready.apart (s : Ready m ρ B c d) {i : I} {x : G}
    (h : x ∈ B i) : x ≠ c := by
  intro he; exact s.free i (he ▸ h)

theorem Ready.bank (s : Ready m ρ B c d) {R : Finset G} {x : G}
    (h : Low m x) (pc : Pad m c) (xc : x ≠ c)
    (hr : m.F ρ ≤ value v ρ R) :
    ∀ i, value v i {x,c} ≤ cost v ρ B R i :=
  low_paid m (s.budget hr) h pc xc

theorem no_wants (s : Ready m ρ B c d)
    (hc : ∀ i, i ≠ ρ → value v i {m.h,c} ≤ value v i (B i))
    (hd : ∀ i, i ≠ ρ → value v i {m.h,d} ≤ value v i (B i)) : Done v := by
  have cover : m.F ρ ≤ value v ρ {m.h,c,d} := s.cover (by simp)
  apply fill0 s cover (mark_three s.pc.nh.symm s.pd.nh.symm s.cd)
  exact safe_three s.pc.nh.symm s.pd.nh.symm s.cd
    (lift_cost (v_mono v m.nonneg ρ (by simp)) hc)
    (lift_cost (v_mono v m.nonneg ρ (by simp)) hd)
    (low_paid m (s.budget cover) s.pc.toLow s.pd s.cd)

theorem bare_small (s : Ready m ρ B c d) (clr : Clear (Edge v ρ B))
    (an : a ≠ ρ) (src : Source v ρ B a) (qa : B a = {q})
    (hq : v ρ q ≤ value v ρ {m.h,d}) : Done v := by
  have cover : m.F ρ ≤ value v ρ {m.h,d} := s.cover (by simp)
  have qc : q ≠ c := s.apart (i:=a) (by simp [qa])
  have hpay (i) : v i q ≤ cost v ρ B {m.h,d} i := by
    have h := source_cost an src (R:={m.h,d}) (by simpa [qa] using hq) i
    simpa [qa] using h
  refine fill1 s clr an an .refl cover (P:={q,c}) ?_ ?_
    (safe_cc m (s.budget cover) m.hm s.pd.active s.pd.nh.symm)
    (safe_two qc hpay (fun i => atom_le (s.budget cover i) s.pc.active))
  · rw [qa]; exact v_mono v m.nonneg a (by simp)
  · intro w
    rw [qa,mark_one,mark_two qc,mark_two s.pd.nh.symm]
    omega

theorem bare_large_guard (s : Ready m ρ B c d) (an : a ≠ ρ)
    (src : Source v ρ B a) (qa : B a = {q}) (big : m.F ρ ≤ v ρ q)
    {z : G} (zm : z ∈ m.C) (qz : q ≠ z) :
    m.F ρ ≤ value v ρ {q,z} ∧ Safe v (cost v ρ B {q,z}) {q,z} := by
  have oq : v ρ q ≤ value v ρ {q,z} := packed_le m ρ (by simp)
  have cover := big.trans oq
  refine ⟨cover,safe_two qz ?_ (fun i => atom_le (s.budget cover i) zm)⟩
  intro i
  simpa [qa] using source_cost an src (R:={q,z}) (by simpa [qa] using oq) i

theorem bare_first (s : Ready m ρ B c d) (clr : Clear (Edge v ρ B))
    (bn : b ≠ ρ) (un : u ≠ ρ) (src : Source v ρ B b)
    (bu : Walk (Edge v ρ B) b u) (qb : B b = {q})
    (win : value v u (B u) < value v u {m.h,d}) : Done v := by
  by_cases hq : v ρ q ≤ value v ρ {m.h,d}
  · exact bare_small s clr bn src qb hq
  have big := (s.cover (R:={m.h,d}) (by simp)).trans (le_of_not_ge hq)
  have qc : q ≠ c := s.apart (i:=b) (by simp [qb])
  obtain ⟨cover,guard⟩ := bare_large_guard s bn src qb big s.pc.active qc
  refine fill1 s clr bn un bu cover win.le ?_ guard
    (safe_cc m (s.budget cover) m.hm s.pd.active s.pd.nh.symm)
  intro w
  rw [qb,mark_one,mark_two qc,mark_two s.pd.nh.symm]
  omega

theorem bare_second (s : Ready m ρ B c d) (clr : Clear (Edge v ρ B))
    (an : a ≠ ρ) (bn : b ≠ ρ) (tn : t ≠ ρ) (un : u ≠ ρ)
    (src : Source v ρ B a) (qa : B a = {q}) (qb : B b = {m.g,z}) (pz : Pad m z)
    (at' : Walk (Edge v ρ B) a t) (bu : Walk (Edge v ρ B) b u)
    (sep : ¬ Walk (Edge v ρ B) b t)
    (wp : value v t (B t) < value v t {m.g,c})
    (wq : value v u (B u) < value v u {m.h,d}) : Done v := by
  by_cases hq : v ρ q ≤ value v ρ {m.h,d}
  · exact bare_small s clr an src qa hq
  have big := (s.cover (R:={m.h,d}) (by simp)).trans (le_of_not_ge hq)
  have qz : q ≠ z := by
    intro e
    have ab : a = b := s.distinct (x:=q) (by simp [qa]) (by simp [qb,e])
    exact sep (ab ▸ at')
  obtain ⟨cover,guard⟩ := bare_large_guard s an src qa big pz.active qz
  refine fill2 s clr an bn tn un at' bu sep cover wp.le wq.le ?_ guard
    (safe_cc m (s.budget cover) m.gm s.pc.active s.pc.ng.symm)
    (safe_cc m (s.budget cover) m.hm s.pd.active s.pd.nh.symm)
  intro w
  rw [qa,qb,mark_one,mark_two qz,mark_two pz.ng.symm,mark_two s.pc.ng.symm,
      mark_two s.pd.nh.symm]
  omega

theorem quiet (s : Ready m ρ B c d) (clr : Clear (Edge v ρ B))
    (bn : b ≠ ρ) (un : u ≠ ρ) (src : Source v ρ B b)
    (bu : Walk (Edge v ρ B) b u) (qb : B b = {x,y}) (xy : x ≠ y)
    (win : value v u (B u) < value v u {m.h,d})
    (px : ∀ i, i ≠ ρ → value v i {x,c} ≤ value v i (B i))
    (py : ∀ i, i ≠ ρ → value v i {y,c} ≤ value v i (B i)) : Done v := by
  have xc : x ≠ c := s.apart (i:=b) (by simp [qb])
  have yc : y ≠ c := s.apart (i:=b) (by simp [qb])
  have pay (i) (ne : i ≠ ρ) : value v i {x,y} ≤ value v i (B i) := by
    simpa [qb] using source_pays src bn i ne
  have protect (R : Finset G) (enough : value v ρ {x,y,c} ≤ value v ρ R) :
      Safe v (cost v ρ B R) {x,y,c} :=
    safe_three xy xc yc
      (lift_cost ((v_mono v m.nonneg ρ (by simp)).trans enough) pay)
      (lift_cost ((v_mono v m.nonneg ρ (by simp)).trans enough) px)
      (lift_cost ((v_mono v m.nonneg ρ (by simp)).trans enough) py)
  by_cases h : m.F ρ ≤ value v ρ {x,y,c}
  · refine fill1 s clr bn un bu h win.le ?_ (protect _ le_rfl)
      (safe_cc m (s.budget h) m.hm s.pd.active s.pd.nh.symm)
    intro w
    rw [qb,mark_three xy xc yc,mark_two xy,mark_two s.pd.nh.symm]
    omega
  · have cover : m.F ρ ≤ value v ρ {m.h,d} := s.cover (by simp)
    refine fill1 s clr bn bn .refl cover (P:={x,y,c}) ?_ ?_
      (safe_cc m (s.budget cover) m.hm s.pd.active s.pd.nh.symm)
      (protect _ ((le_of_not_ge h).trans cover))
    · rw [qb]; exact v_mono v m.nonneg b (by simp)
    · intro w
      rw [qb,mark_three xy xc yc,mark_two xy,mark_two s.pd.nh.symm]
      omega

theorem second_pair (s : Ready m ρ B c d) (clr : Clear (Edge v ρ B))
    (an : a ≠ ρ) (bn : b ≠ ρ) (tn : t ≠ ρ) (un : u ≠ ρ)
    (src : Source v ρ B a) (qa : B a = {x,y}) (ax : Low m x) (ay : Low m y)
    (xy : x ≠ y) (qb : B b = {m.g,z}) (pz : Pad m z)
    (at' : Walk (Edge v ρ B) a t) (bu : Walk (Edge v ρ B) b u)
    (sep : ¬ Walk (Edge v ρ B) b t)
    (wp : value v t (B t) < value v t {m.g,c})
    (wq : value v u (B u) < value v u {m.h,d}) : Done v := by
  have ab : a ≠ b := fun e => sep (e ▸ at')
  have pays {R : Finset G} (enough : value v ρ {x,y} ≤ value v ρ R) :
      ∀ i, value v i {x,y} ≤ cost v ρ B R i := by
    intro i
    simpa [qa] using source_cost an src (R:=R) (by simpa [qa] using enough) i
  by_cases h : value v ρ {x,y} ≤ m.F ρ
  · have cover : m.F ρ ≤ value v ρ {m.h,d} := s.cover (by simp)
    have xc : x ≠ c := s.apart (i:=a) (by simp [qa])
    have yc : y ≠ c := s.apart (i:=a) (by simp [qa])
    refine fill1 s clr an an .refl cover (P:={x,y,c}) ?_ ?_
      (safe_cc m (s.budget cover) m.hm s.pd.active s.pd.nh.symm)
      (safe_low m (s.budget cover) ax ay s.pc xy xc yc (pays (h.trans cover)))
    · rw [qa]; exact v_mono v m.nonneg a (by simp)
    · intro w
      rw [qa,mark_three xy xc yc,mark_two xy,mark_two s.pd.nh.symm]
      omega
  · have xz : x ≠ z := by
      intro e; exact ab (s.distinct (x:=x) (by simp [qa]) (by simp [qb,e]))
    have yz : y ≠ z := by
      intro e; exact ab (s.distinct (x:=y) (by simp [qa]) (by simp [qb,e]))
    have en : value v ρ {x,y} ≤ value v ρ {x,y,z} := v_mono v m.nonneg ρ (by simp)
    have cover := (le_of_not_ge h).trans en
    refine fill2 s clr an bn tn un at' bu sep cover wp.le wq.le ?_
      (safe_low m (s.budget cover) ax ay pz xy xz yz (pays en))
      (safe_cc m (s.budget cover) m.gm s.pc.active s.pc.ng.symm)
      (safe_cc m (s.budget cover) m.hm s.pd.active s.pd.nh.symm)
    intro w
    rw [qa,qb,mark_three xy xz yz,mark_two xy,mark_two pz.ng.symm,
        mark_two s.pc.ng.symm,mark_two s.pd.nh.symm]
    omega

theorem from_demand (s : Ready m ρ B c d) (o : Opt m ρ B)
    (un : u ≠ ρ) (win : value v u (B u) < value v u {m.h,d}) : Done v := by
  classical
  have clr := clear_edge s o
  obtain ⟨b,bn,src,bu⟩ := ordinary_origin clr un
  have cheap {a : G} (ha : Low m a) (ac : a ≠ c) :
      ∀ i, i ≠ ρ → value v i {a,c} ≤ value v i (B i) :=
    fun i _ => low_paid m s.paid ha s.pc ac i
  have formb := s.form b bn
  generalize qb : B b = Q at formb
  cases formb with
  | @bare x hx =>
    exact bare_first s clr bn un src bu qb win
  | @pair x y hx hy nxy =>
    exact quiet s clr bn un src bu qb nxy win
      (cheap hx (s.apart (i:=b) (by simp [qb])))
      (cheap hy (s.apart (i:=b) (by simp [qb])))
  | @special z pz =>
    by_cases no : ∀ i, i ≠ ρ → value v i {m.g,c} ≤ value v i (B i)
    · exact quiet s clr bn un src bu qb pz.ng.symm win no
        (cheap pz.toLow (s.apart (i:=b) (by simp [qb])))
    push Not at no
    obtain ⟨t,tn,wp⟩ := no
    have sep := no_self_path s o bn tn qb pz wp
    obtain ⟨a,an,sa,at'⟩ := ordinary_origin clr tn
    have forma := s.form a an
    generalize qa : B a = P at forma
    cases forma with
    | @bare x hx =>
      exact bare_second s clr an bn tn un sa qa qb pz at' bu sep wp win
    | @pair x y hx hy xy =>
      exact second_pair s clr an bn tn un sa qa hx hy xy qb pz at' bu sep wp win
    | @special y py =>
      have e : a = b := s.distinct (x:=m.g) (by simp [qa]) (by simp [qb])
      exact (sep (e ▸ at')).elim

theorem reserve_exit (s : Ready m ρ B c d) : ∃ a : OwnerMap I G, IsEFX v a := by
  classical
  obtain ⟨W,x,y,r,o⟩ := choose_opt s
  by_cases hy : ∀ i, i ≠ ρ → value v i {m.h,y} ≤ value v i (W i)
  · by_cases hx : ∀ i, i ≠ ρ → value v i {m.h,x} ≤ value v i (W i)
    · exact no_wants r hx hy
    push Not at hx
    obtain ⟨t,tn,wt⟩ := hx
    exact from_demand r.flip o tn wt
  push Not at hy
  obtain ⟨u,un,wu⟩ := hy
  exact from_demand r o un wu

end Endgame

/-! Obtaining the named reserve from arbitrary paid four-pair stock. -/
section Setup
variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {m : Market v} {B : I → Finset G} {A : Finset I} {z : G}

structure Four (m : Market v) (B : I → Finset G) (A : Finset I) (z : G) : Prop where
  size : A.card = 4
  spare : z ∈ m.C
  pairs : ∀ i ∈ A, (B i).card = 2 ∧ B i ⊆ m.C
  singles : ∀ i, i ∉ A → ∃ q ∉ m.C, B i = {q}
  paid : ∀ i, m.F i ≤ value v i (B i)
  stock : ∀ x, count B x + bit z x = 1

theorem Four.unique (s : Four m B A z) {i j : I} {x : G}
    (pi : x ∈ B i) (pj : x ∈ B j) : i = j := by
  apply unique_of_count _ pi pj
  have := s.stock x
  omega

theorem Four.free (s : Four m B A z) (i : I) : z ∉ B i := by
  intro h
  have one : mark (B i) z = 1 := ite_eq_left h
  have b : bit z z = 1 := by simp [bit]
  have := own_le B i z
  have := s.stock z
  omega

def lowSlots (m : Market v) (B : I → Finset G) (A : Finset I) :=
  A.filter (fun i => m.h ∉ B i ∧ m.g ∉ B i)

theorem Four.low_stock (s : Four m B A z) :
    (lowSlots m B A).biUnion B ⊆ m.K ∧
    ((lowSlots m B A).biUnion B).card = (lowSlots m B A).card * 2 := by
  constructor
  · intro c hc
    obtain ⟨i,hi,hci⟩ := mem_biUnion.mp hc
    obtain ⟨ia,nh,ng⟩ := mem_filter.mp hi
    obtain ⟨card,sub⟩ := s.pairs i ia
    obtain ⟨x,y,xy,q⟩ := card_eq_two.mp card
    have h (a : G) (ha : a ∈ B i) : Low m a :=
      ⟨sub ha,fun e => nh (e ▸ ha),fun e => ng (e ▸ ha)⟩
    have hx := h x (by simp [q])
    have hy := h y (by simp [q])
    have pay := s.paid i
    rw [q,v_two v i xy] at pay
    by_contra ck
    rw [q] at hci
    simp only [mem_insert,mem_singleton] at hci
    rcases hci with rfl|rfl
    · exact (m.scarce i _ y hx.active hx.nh hx.ng ck hy.active hy.nh hy.ng xy).not_ge pay
    · rw [add_comm] at pay
      exact (m.scarce i _ x hy.active hy.nh hy.ng ck hx.active hx.nh hx.ng xy.symm).not_ge pay
  · have pd : (↑(lowSlots m B A) : Set I).PairwiseDisjoint B := by
      intro i _ j _ ne
      exact Finset.disjoint_left.mpr (fun _ hi hj => ne (s.unique hi hj))
    rw [card_biUnion pd]
    calc
      _ = ∑ _i ∈ lowSlots m B A, 2 := by
        apply sum_congr rfl
        intro i hi
        exact (s.pairs i (mem_filter.mp hi).1).1
      _ = _ := by simp

theorem Four.two_holders (s : Four m B A z) (ks : m.K.card ≤ 4) :
    ∃ r ∈ A, ∃ t ∈ A, r ≠ t ∧ m.h ∈ B r ∧ m.g ∈ B t := by
  classical
  obtain ⟨sub,card⟩ := s.low_stock
  have le := card_le_card sub
  let L := lowSlots m B A
  have l2 : L.card ≤ 2 := by unfold L; omega
  have ls : L ⊆ A := filter_subset _ _
  have n := card_sdiff_add_card_eq_card ls
  have four := s.size
  obtain ⟨r,hr,t,ht,rt⟩ := one_lt_card.mp (show 1 < (A \ L).card by omega)
  have either (i) (hi : i ∈ A \ L) : m.h ∈ B i ∨ m.g ∈ B i := by
    obtain ⟨ia,ni⟩ := mem_sdiff.mp hi
    by_cases hm : m.h ∈ B i
    · exact Or.inl hm
    by_cases gm : m.g ∈ B i
    · exact Or.inr gm
    exact (ni (mem_filter.mpr ⟨ia,hm,gm⟩)).elim
  have ra := (mem_sdiff.mp hr).1
  have ta := (mem_sdiff.mp ht).1
  rcases either r hr with rH|rG <;> rcases either t ht with tH|tG
  · exact (rt (s.unique rH tH)).elim
  · exact ⟨r,ra,t,ta,rt,rH,tG⟩
  · exact ⟨t,ta,r,ra,rt.symm,tH,rG⟩
  · exact (rt (s.unique rG tG)).elim

theorem Four.low_full (s : Four m B A z) (ks : m.K.card ≤ 4)
    {r t : I} (hr : m.h ∈ B r) (gt : m.g ∈ B t) :
    (lowSlots m B A).biUnion B = m.K := by
  classical
  let L := lowSlots m B A
  have sub : A ⊆ insert r (insert t L) := by
    intro i ia
    by_cases ir : i = r
    · simp [ir]
    by_cases it : i = t
    · simp [it]
    have il : i ∈ L := mem_filter.mpr ⟨ia,fun h => ir (s.unique h hr),
      fun g => it (s.unique g gt)⟩
    simp [il]
  have bound := card_le_card sub
  have b1 := card_insert_le r (insert t L)
  have b2 := card_insert_le t L
  have n4 := s.size
  have min : 2 ≤ (lowSlots m B A).card := show 2 ≤ L.card by omega
  obtain ⟨sk,card⟩ := s.low_stock
  exact eq_of_subset_of_card_le sk (by omega)

theorem Four.mate (s : Four m B A z) {i : I} (ia : i ∈ A)
    {x : G} (xm : x ∈ B i) :
    ∃ y ∈ m.C, x ≠ y ∧ B i = {x,y} := by
  obtain ⟨card,sub⟩ := s.pairs i ia
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp card
  rw [e] at xm
  simp only [mem_insert,mem_singleton] at xm
  rcases xm with rfl|rfl
  · exact ⟨b,sub (by simp [e]),ab,e⟩
  · exact ⟨a,sub (by simp [e]),ab.symm,e.trans (pair_comm _ _)⟩

def Market.reverse (m : Market v) : Market v where
  C := m.C
  K := m.K
  h := m.g
  g := m.h
  hg := m.hg.symm
  hm := m.gm
  gm := m.hm
  nonneg := m.nonneg
  top i x h := by rw [max_comm]; exact m.top i x h
  scarce i c t ac cg ch out at' tg th ct := by
    rw [max_comm]
    exact m.scarce i c t ac ch cg out at' th tg ct

@[simp] theorem Market.reverse_F (m : Market v) (i : I) :
    m.reverse.F i = m.F i := max_comm _ _

theorem Pad.reverse {x : G} (p : Pad m x) : Pad m.reverse x :=
  ⟨⟨p.active,p.ng,p.nh⟩,p.outside⟩

theorem Four.reverse (s : Four m B A z) : Four m.reverse B A z where
  size := s.size
  spare := s.spare
  pairs := s.pairs
  singles := s.singles
  paid i := by rw [Market.reverse_F]; exact s.paid i
  stock := s.stock

theorem Four.other (s : Four m B A z)
    {r t : I} (hr : m.h ∈ B r) (gt : m.g ∈ B t) (i : I) (ir : i ≠ r) (it : i ≠ t) :
    Seat m (B i) := by
  by_cases ia : i ∈ A
  · obtain ⟨card,sub⟩ := s.pairs i ia
    obtain ⟨x,y,nxy,q⟩ := card_eq_two.mp card
    have low (k : G) (ki : k ∈ B i) : Low m k :=
      ⟨sub ki,fun e => ir (s.unique (e ▸ ki) hr),fun e => it (s.unique (e ▸ ki) gt)⟩
    have hx := low x (by simp [q])
    have hy := low y (by simp [q])
    rw [q]
    exact .pair hx hy nxy
  · obtain ⟨q,hq,e⟩ := s.singles i ia
    rw [e]
    exact .bare hq

theorem Four.layout (s : Four m B A z) {r t : I} {a b : G}
    (rt : r ≠ t) (pa : Pad m a) (pb : Pad m b) (pz : Pad m z) (az : a ≠ z)
    (other : ∀ i, i ≠ r → i ≠ t → Seat m (B i))
    (fr : m.F r = v r m.h) (ft : m.F t ≤ value v t {m.g,b})
    (stock : ∀ w, mark (B r) w + mark (B t) w =
      bit m.h w + bit m.g w + bit a w + bit b w) : Done v := by
  let L := Function.update B t ({m.g,b} : Finset G)
  let N := Function.update L r ({m.h} : Finset G)
  apply reserve_exit (m:=m) (ρ:=r) (B:=N) (c:=a) (d:=z)
  refine ⟨fr,by simp [N],pa,pz,az,?_,?_,?_⟩
  · intro i
    by_cases ir : i = r
    · subst i; simp [N,fr]
    by_cases it : i = t
    · subst i; simpa [N,L,rt.symm] using ft
    simpa [N,L,ir,it] using s.paid i
  · intro w
    have c₁ := count_up B t {m.g,b} w
    have c₂ := count_up L r {m.h} w
    change count L w + _ = _ at c₁
    change count N w + _ = _ at c₂
    have lr : L r = B r := by simp [L,rt]
    rw [lr,mark_one] at c₂
    rw [mark_two pb.ng.symm] at c₁
    have := s.stock w
    have := stock w
    omega
  · intro i ir
    by_cases it : i = t
    · subst i
      simpa [N,L,rt.symm] using (Seat.special pb)
    simpa [N,L,ir,it] using other i ir it

/-- The two-top quartet-support hypothesis closes a paid four-pair placement.
No genericity, positivity, or restriction on the values of exterior bare goods. -/
theorem quartet_close (s : Four m B A z) (ks : m.K.card ≤ 4) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  classical
  obtain ⟨r,ra,t,ta,rt,hr,gt⟩ := s.two_holders ks
  obtain ⟨a,ac,ha,qr⟩ := s.mate ra hr
  obtain ⟨b,bc,gb,qt⟩ := s.mate ta gt
  have full := s.low_full ks hr gt
  have ar : a ∈ B r := by simp [qr]
  have bt : b ∈ B t := by simp [qt]
  have az : a ≠ z := by intro e; exact s.free r (e ▸ ar)
  have bz : b ≠ z := by intro e; exact s.free t (e ▸ bt)
  have pa : Pad m a := by
    refine ⟨⟨ac,ha.symm,fun e => rt (s.unique (e ▸ ar) gt)⟩,?_⟩
    rw [← full]
    intro mem
    obtain ⟨j,hj,aj⟩ := mem_biUnion.mp mem
    have jr := s.unique aj ar
    subst j
    exact (mem_filter.mp hj).2.1 hr
  have pb : Pad m b := by
    refine ⟨⟨bc,fun e => rt.symm (s.unique (e ▸ bt) hr),gb.symm⟩,?_⟩
    rw [← full]
    intro mem
    obtain ⟨j,hj,bj⟩ := mem_biUnion.mp mem
    have jt := s.unique bj bt
    subst j
    exact (mem_filter.mp hj).2.2 gt
  have pz : Pad m z := by
    refine ⟨⟨s.spare,fun e => s.free r (e.symm ▸ hr),fun e => s.free t (e.symm ▸ gt)⟩,?_⟩
    rw [← full]
    intro mem
    obtain ⟨j,_,zj⟩ := mem_biUnion.mp mem
    exact s.free j zj
  by_cases rh : v r m.g ≤ v r m.h
  · have fr : m.F r = v r m.h := max_eq_left rh
    refine s.layout rt pa pb pz az (s.other hr gt) fr (by rw [← qt]; exact s.paid t) ?_
    intro w
    rw [qr,qt,mark_two ha,mark_two gb]
    omega
  by_cases tg : v t m.h ≤ v t m.g
  · have fr : m.reverse.F t = v t m.reverse.h := by
      rw [Market.reverse_F]; exact max_eq_right tg
    have ft : m.reverse.F r ≤ value v r {m.reverse.g,a} := by
      rw [Market.reverse_F]
      change m.F r ≤ value v r {m.h,a}
      rw [← qr]
      exact s.paid r
    refine s.reverse.layout rt.symm pb.reverse pa.reverse pz.reverse bz
      (s.reverse.other gt hr) fr ft ?_
    intro w
    rw [qr,qt,mark_two ha,mark_two gb]
    change _ = bit m.g w + bit m.h w + bit b w + bit a w
    omega
  have fr : m.F t = v t m.h := max_eq_left (le_of_not_ge tg)
  have ft : m.F r ≤ value v r {m.g,a} := by
    have rg : m.F r = v r m.g := max_eq_right (le_of_not_ge rh)
    rw [rg]
    exact packed_le m r (by simp)
  refine s.layout rt.symm pb pa pz bz (fun i it ir => s.other hr gt i ir it) fr ft ?_
  intro w
  rw [qr,qt,mark_two ha,mark_two gb]
  omega

end Setup

/-! Public entrance in ordinary disjoint-bundle notation. -/
section Endpoint
variable [Fintype I] [Fintype G] [DecidableEq G]

theorem stock_of_cover {B : I → Finset G} {z : G}
    (free : ∀ i, z ∉ B i)
    (cover : ∀ x, x ≠ z → ∃ i, x ∈ B i)
    (unique : ∀ i j x, x ∈ B i → x ∈ B j → i = j) :
    ∀ x, count B x + bit z x = 1 := by
  classical
  intro x
  by_cases xz : x = z
  · subst x; simp [count,mark,bit,free]
  obtain ⟨i,hi⟩ := cover x xz
  unfold count
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [mark,bit,hi,xz]
  · intro j _ ne
    have nj : x ∉ B j := fun hj => ne (unique j i x hj hi)
    simp [mark,nj]

/-- Direct quartet theorem for labelled physical goods at arbitrary nonnegative prices.
Four pairs, one spare and the exterior singletons determine the inventory.
Only an upper bound on the supporting set is required. -/
theorem paid_four_quartet (v : I → G → ℝ) (nn : ∀ i x, 0 ≤ v i x)
    (C K : Finset G) (h g z : G) (B : I → Finset G) (A : Finset I)
    (hg : h ≠ g) (hm : h ∈ C) (gm : g ∈ C)
    (top : ∀ i x, x ∈ C → v i x ≤ max (v i h) (v i g))
    (ks : K.card ≤ 4)
    (support : ∀ i x y, x ∈ C \ {h,g} → y ∈ C \ {h,g} → x ≠ y →
      max (v i h) (v i g) ≤ v i x + v i y → x ∈ K ∧ y ∈ K)
    (sz : A.card = 4) (zm : z ∈ C)
    (pairs : ∀ i ∈ A, (B i).card = 2 ∧ B i ⊆ C)
    (singles : ∀ i, i ∉ A → ∃ q ∉ C, B i = {q})
    (free : ∀ i, z ∉ B i)
    (cover : ∀ x, x ≠ z → ∃ i, x ∈ B i)
    (unique : ∀ i j x, x ∈ B i → x ∈ B j → i = j)
    (paid : ∀ i x, x ∈ C → v i x ≤ value v i (B i)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  classical
  let m : Market v := {
    C := C, K := K, h := h, g := g, hg := hg, hm := hm, gm := gm,
    nonneg := nn, top := top
    scarce := by
      intro i c t cm ch cg ck tm th tg ct
      apply lt_of_not_ge
      intro p
      exact ck (support i c t (by simp [cm,ch,cg]) (by simp [tm,th,tg]) ct p).1 }
  have s : Four m B A z :=
    ⟨sz,zm,pairs,singles,fun i => max_le (paid i h hm) (paid i g gm),
      stock_of_cover free cover unique⟩
  exact quartet_close s ks

/-- Set-valued interface for the funded-pair support dispatch. -/
theorem paid_four_quartet_sets (v : I → G → ℝ) (nn : ∀ i x, 0 ≤ v i x)
    (C K : Finset G) (h g z : G) (B : I → Finset G) (A : Finset I)
    (hg : h ≠ g) (hm : h ∈ C) (gm : g ∈ C)
    (top : ∀ i x, x ∈ C → v i x ≤ max (v i h) (v i g))
    (ks : K.card ≤ 4)
    (support : ∀ i (E : Finset G), E ⊆ C \ {h,g} → E.card = 2 →
      max (v i h) (v i g) ≤ value v i E → E ⊆ K)
    (sz : A.card = 4) (zm : z ∈ C)
    (pairs : ∀ i ∈ A, (B i).card = 2 ∧ B i ⊆ C)
    (singles : ∀ i, i ∉ A → ∃ q ∉ C, B i = {q})
    (free : ∀ i, z ∉ B i)
    (cover : ∀ x, x ≠ z → ∃ i, x ∈ B i)
    (unique : ∀ i j x, x ∈ B i → x ∈ B j → i = j)
    (paid : ∀ i x, x ∈ C → v i x ≤ value v i (B i)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  refine paid_four_quartet v nn C K h g z B A hg hm gm top ks ?_
    sz zm pairs singles free cover unique paid
  intro i x y hx hy xy pay
  have sub : ({x,y} : Finset G) ⊆ C \ {h,g} := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact hx
    · exact hy
  have ok := support i _ sub (card_pair xy) (by rw [v_two v i xy]; exact pay)
  exact ⟨ok (by simp),ok (by simp)⟩

#print axioms paid_four_quartet
#print axioms paid_four_quartet_sets

end Endpoint

end
end EFXNPlusFive.Quartet
