import EFXNPlusFive.CommonTopMenu

/-! Concrete common-top packet menus with the original spare, old
sourcehood, and sums on the old physical bundles. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O : I → Finset G} {C A B P T H : Finset G}
variable {p t m k : I} {h g x y u a b : G}

structure Spare (C : Finset G) (O : I → Finset G) (g : G) : Prop where
  mem : g ∈ C
  free : ∀ i, g ∉ O i
  others : ∀ x ∈ C, x ≠ g → ∃ i, x ∈ O i

/-- Pad the first two packets separately by disjoint pieces of the
third packet plus g. Either piece is allowed to be empty. -/
theorem parts_of_old (U : PaidThree v C {p,t,m} O) (G₀ : Spare C O g)
    (S : Parts (insert g (O m)) A B H) :
    Parts C (O p ∪ A) (O t ∪ B) H := by
  obtain ⟨pt,pm,tm⟩ := distinct U
  have avoid (i) (ne : i ≠ m) (z : G) (hz : z ∈ O i) : z ∉ insert g (O m) := by
    intro h'
    rcases mem_insert.mp h' with e|hm
    · exact G₀.free i (e ▸ hz)
    exact ne (U.unique _ _ _ hz hm)
  have paid (z : G) (hz : z ∈ insert g (O m)) : z ∈ C := by
    rcases mem_insert.mp hz with he|hm
    · rw [he]; exact G₀.mem
    exact (U.active m (by simp)).2 hm
  have only (i) (ne : i ≠ m) (z : G) (hz : z ∈ O i) :
      z ∉ A ∧ z ∉ B ∧ z ∉ H := by
    have n := avoid i ne z hz
    rw [S.cover] at n
    simpa only [not_or] using n
  refine ⟨?_,?_,?_,?_⟩
  · intro z
    simp only [mem_union]
    constructor
    · intro hz
      by_cases h' : z ∈ insert g (O m)
      · rcases (S.cover z).mp h' with ha|hb|hh
        · exact Or.inl (Or.inr ha)
        · exact Or.inr (Or.inl (Or.inr hb))
        · exact Or.inr (Or.inr hh)
      obtain ⟨i,hi⟩ := G₀.others z hz (fun e => h' (by rw [e];simp))
      have act : i ∈ ({p,t,m} : Finset I) := by
        by_contra n
        obtain ⟨q,hq,eq⟩ := U.bare i n
        rw [eq,mem_singleton] at hi
        exact hq (hi ▸ hz)
      simp only [mem_insert,mem_singleton] at act
      rcases act with e|e|e
      · exact Or.inl (Or.inl (e ▸ hi))
      · exact Or.inr (Or.inl (Or.inl (e ▸ hi)))
      · exact (h' (mem_insert_of_mem (e ▸ hi))).elim
    · rintro ((hp|ha)|(ht|hb)|hh)
      · exact (U.active p (by simp)).2 hp
      · exact paid z ((S.cover z).mpr (Or.inl ha))
      · exact (U.active t (by simp)).2 ht
      · exact paid z ((S.cover z).mpr (Or.inr (Or.inl hb)))
      · exact paid z ((S.cover z).mpr (Or.inr (Or.inr hh)))
  · intro z hp ht
    rcases mem_union.mp hp with hp|ha <;> rcases mem_union.mp ht with ht|hb
    · exact pt (U.unique _ _ _ hp ht)
    · exact (only p pm z hp).2.1 hb
    · exact (only t tm z ht).1 ha
    · exact S.pt z ha hb
  · intro z hp
    exact (mem_union.mp hp).elim (fun hp => (only p pm z hp).2.2) (S.ph z)
  · intro z ht
    exact (mem_union.mp ht).elim (fun ht => (only t tm z ht).2.2) (S.th z)

omit [DecidableEq I] in
theorem major_pair (nn : ∀ i z, 0 ≤ v i z) {i : I} {z : G}
    (hx : h ≠ x) (cap : v i z ≤ v i h) :
    value v i {z,x} ≤ value v i {h,x} := by
  by_cases e : z = x
  · subst z
    apply mono_value nn
    simp
  simp only [value,sum_insert (show z ∉ ({x} : Finset G) by simpa using e),
    sum_insert (show h ∉ ({x} : Finset G) by simpa using hx),sum_singleton]
  exact add_le_add_left cap _

omit [DecidableEq I] in
theorem pad_heads (nn : ∀ i z, 0 ≤ v i z) {i : I} {w : ℝ}
    (two : P.card = 2) (whole : value v i P ≤ w)
    (mixed : ∀ z ∈ P, value v i {z,x} ≤ w) :
    Heads v i (insert x P) w := by
  intro y hy
  by_cases eq : y = x
  · rw [eq]
    exact (mono_value nn i (erase_insert_subset x P)).trans whole
  have hin := (mem_insert.mp hy).resolve_left eq
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (P.erase y).card = 1 by
    rw [card_erase_of_mem hin,two])
  have hz' : z ∈ P := (erase_subset y P) (by rw [hz];simp)
  rw [erase_insert_of_ne (Ne.symm eq),hz,show insert x ({z} : Finset G) = {z,x} from pair_comm _ _]
  exact mixed z hz'

omit [DecidableEq I] in
theorem old_pad {i : I} {w : ℝ} (nn : ∀ i z, 0 ≤ v i z)
    (two : P.card = 2) (whole : value v i P ≤ w)
    (cap : ∀ z ∈ P, v i z ≤ v i h) (hx : h ≠ x) (bank : value v i {h,x} ≤ w) :
    Heads v i (insert x P) w :=
  pad_heads nn two whole (fun z hz => (major_pair nn hx (cap z hz)).trans bank)

/-- [892] §2. The actual pads x,y on the two low pairs are paid
using old physical deletions from M and common top h. -/
theorem triple_menu [Fintype I] [Fintype G] (nn : ∀ i z, 0 ≤ v i z)
    (U : PaidThree v C {p,t,m} O) (G₀ : Spare C O g) (M : O m = {h,x,y})
    (hx : h ≠ x) (hy : h ≠ y) (xy : x ≠ y)
    (pp : (O p).card = 2) (tt : (O t).card = 2)
    (top : ∀ i z, z ∈ C → v i z ≤ v i h)
    (clr : Clear (Arrow v O)) (psrc : ∀ i, value v i (O p) ≤ value v i (O i))
    (tsrc : ∀ i, value v i (O t) ≤ value v i (O i))
    (blocked : Shut v O m {h,g}) (want : Wants v O t {h,g}) (more : Wants v O p {h,g}) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  have xg : x ≠ g := fun e => G₀.free m (by rw [M,← e]; simp)
  have yg : y ≠ g := fun e => G₀.free m (by rw [M,← e]; simp)
  have small : Parts (insert g (O m)) {x} {y} {h,g} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro z; rw [M]; simp only [mem_insert,mem_singleton,or_left_comm,or_comm]
    · intro z hz; rw [mem_singleton.mp hz]; simpa using xy
    · intro z hz; rw [mem_singleton.mp hz]; simp [hx.symm,xg]
    · intro z hz; rw [mem_singleton.mp hz]; simp [hy.symm,yg]
  have S : Parts C (insert x (O p)) (insert y (O t)) {h,g} := by
    simpa only [union_comm (O p) {x},union_comm (O t) {y},singleton_union]
      using parts_of_old U G₀ small
  have hc : h ∈ C := (U.active m (by simp)).2 (by rw [M]; simp)
  refine two_paths nn U S ?_ (subset_insert _ _) (subset_insert _ _) clr psrc tsrc
    blocked want more
  intro i
  have px : value v i {h,x} ≤ value v i (O i) := by
    have hb := U.efx i m y (by rw [M];simp)
    rw [M,erase_insert_of_ne hy,erase_insert_of_ne xy,erase_singleton] at hb
    exact hb
  have py : value v i {h,y} ≤ value v i (O i) := by
    have hb := U.efx i m x (by rw [M];simp)
    rw [M,erase_insert_of_ne hx,erase_insert (show x ∉ ({y} : Finset G) by simpa using xy)] at hb
    exact hb
  exact ⟨old_pad nn pp (psrc i) (fun z hz => top i z ((U.active p (by simp)).2 hz)) hx px,
    old_pad nn tt (tsrc i) (fun z hz => top i z ((U.active t (by simp)).2 hz)) hy py,
    pair_heads nn (U.paid i h hc) (U.paid i g G₀.mem)⟩

/-- [908] §1. Only the u-mixed pairs through O p are assumed paid;
M need not be a source. The ordinary old T needs no extra guard. -/
theorem pair_menu [Fintype I] [Fintype G] (nn : ∀ i z, 0 ≤ v i z)
    (U : PaidThree v C {p,t,m} O) (G₀ : Spare C O g) (M : O m = {h,u})
    (hu : h ≠ u) (pp : (O p).card = 2)
    (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (clr : Clear (Arrow v O)) (psrc : ∀ i, value v i (O p) ≤ value v i (O i))
    (tsrc : ∀ i, value v i (O t) ≤ value v i (O i))
    (blocked : Shut v O m {h,g}) (want : Wants v O t {h,g}) :
    (∃ f : OwnerMap I G, IsEFX v f) ∨
      (Shut v O p {h,g} ∧ ∃ x ∈ insert u (O p),
        max (value v m (O t)) (value v m {h,g}) < value v m ((insert u (O p)).erase x)) := by
  have ug : u ≠ g := fun e => G₀.free m (by rw [M,← e]; simp)
  have small : Parts (insert g (O m)) {u} ∅ {h,g} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro z; rw [M]; simp only [mem_insert,mem_singleton,notMem_empty,false_or,
        or_left_comm,or_comm]
    · intro z _; simp
    · intro z hz; rw [mem_singleton.mp hz]; simp [hu.symm,ug]
    · intro z hz; simp at hz
  have S : Parts C (insert u (O p)) (O t) {h,g} := by
    simpa only [union_comm (O p) {u},singleton_union,union_empty] using parts_of_old U G₀ small
  have hc : h ∈ C := (U.active m (by simp)).2 (by rw [M]; simp)
  refine menu nn U S ?_ (subset_insert _ _) (Subset.refl _) clr psrc tsrc blocked want
  exact fun i => ⟨pad_heads nn pp (psrc i) (mixed i),U.efx i t,
    pair_heads nn (U.paid i h hc) (U.paid i g G₀.mem)⟩

#print axioms triple_menu
#print axioms pair_menu

/-- The mixed assumption follows immediately under the third source,
but was not required to be obtained that way. -/
theorem mixed_of_source (nn : ∀ i z, 0 ≤ v i z)
    (U : PaidThree v C {p,t,m} O) (M : O m = {h,u}) (hu : h ≠ u)
    (top : ∀ i z, z ∈ C → v i z ≤ v i h)
    (msrc : ∀ i, value v i (O m) ≤ value v i (O i)) :
    ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i) := by
  intro i z hz
  have cap := top i z ((U.active p (by simp)).2 hz)
  exact (major_pair nn hu cap).trans (by rw [← M]; exact msrc i)

#print axioms mixed_of_source

end
end EFXNPlusFive.CommonTopMenu

