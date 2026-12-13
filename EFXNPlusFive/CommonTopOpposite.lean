import EFXNPlusFive.CommonTopCounter

/-! [928] §1 without a parallel-class assumption. An outside bidder
can take its ticket along the last active suffix. The other active slot
buys E, and t compares the two alternate tickets head by head. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z : G} {σ τ ρ : Equiv.Perm I}

omit [DecidableEq G] [Fintype I] [Fintype G] in
theorem tail_swap (U : PaidThree v C {p,t,m} O) : PaidThree v C {p,m,t} O :=
  rotate_old (rotate_old (swapped U))

omit [DecidableEq G] [Fintype I] [Fintype G] in
theorem Parts.trim {A : Finset G} (S : Parts C P T H)
    (p2 : 2 ≤ P.card) (t2 : 2 ≤ T.card) (a2 : 2 ≤ A.card) (sub : A ⊆ H) :
    Patch C P T A := by
  exact ⟨⟨p2,fun y hy => (S.cover y).mpr (Or.inl hy)⟩,
    ⟨t2,fun y hy => (S.cover y).mpr (Or.inr (Or.inl hy))⟩,
    ⟨a2,fun y hy => (S.cover y).mpr (Or.inr (Or.inr (sub hy)))⟩,
    S.pt,fun y hy ha => S.ph y hy (sub ha),fun y hy ha => S.th y hy (sub ha)⟩

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem P_heads (i : I) : Heads v i (O p) (v i h) := by
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp L.pair
  have cap := (L.paid.active p (by simp)).2
  rw [hab]
  exact pair_heads L.trial.nn (L.highest.best i a (cap (by rw [hab];simp)))
    (L.highest.best i b (cap (by rw [hab];simp)))

theorem alternate_parts (hz : z ∈ O t) :
    Parts C (O p) (insert z (O m)) (insert g ((O t).erase z)) := by
  have gz : g ≠ z := fun e => L.spare.free t (e.symm ▸ hz)
  have rest : Parts (insert g (O t)) ∅ {z} (insert g ((O t).erase z)) := by
    refine ⟨?_,by simp,by simp,?_⟩
    · intro y
      simp only [mem_insert,mem_singleton,notMem_empty,false_or,mem_erase]
      constructor
      · rintro (e|hy)
        · exact Or.inr (Or.inl e)
        by_cases e : y = z
        · exact Or.inl e
        exact Or.inr (Or.inr ⟨e,hy⟩)
      · rintro (e|e|⟨_,hy⟩)
        · exact Or.inr (e.symm ▸ hz)
        · exact Or.inl e
        · exact Or.inr hy
    · intro a ha
      rw [mem_singleton.mp ha]; simp [gz.symm]
  simpa only [union_empty,union_comm (O m) {z},singleton_union]
    using parts_of_old (tail_swap L.paid) L.spare rest

theorem Z_guard (msrc : Source v O m) (hz : z ∈ O t) :
    Early.Guarded v O (insert g ((O t).erase z)) :=
  L.alternate_guard (L.first_cut (L.mixed_if_source msrc)).2.2 hz

/-- A strict m-origin dispute on V+g forces a strict h+z request
somewhere. Both physical trials keep P untouched. -/
theorem demand_X (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) :
    ∃ i, value v i (O i) < value v i {h,z} := by
  by_contra none
  have X (i : I) : value v i {h,z} ≤ value v i (O i) :=
    le_of_not_gt (fun h' => none ⟨i,h'⟩)
  have old (i : I) :
      Buys v (O p) (insert z (O m)) (insert g ((O t).erase z)) i (value v i (O i)) := by
    have card : (O m).card = 2 := by rw [L.topPair,card_pair L.hu]
    exact ⟨L.paid.efx i p,old_pad L.trial.nn card (msrc i)
      (fun y hy => L.highest.best i y ((L.paid.active m (by simp)).2 hy))
      (L.not_top hz) (X i),L.Z_guard msrc hz i⟩
  have cap := atom_le L.trial.nn t (show h ∈ insert z (O m) from mem_insert_of_mem L.at_m)
  have ph : Heads v t (O p) (value v t (insert z (O m))) :=
    fun x hx => (L.P_heads t x hx).trans cap
  apply L.trial.no
  rcases le_total (value v t (insert z (O m))) (value v t (insert g ((O t).erase z)))
      with az|za
  · exact straight L.trial.nn (tail_swap L.paid) (L.alternate_parts hz) old
      (Subset.refl _) (subset_insert _ _)
      ⟨fun x hx => (ph x hx).trans az,heads_of_ge L.trial.nn az,self_heads L.trial.nn _ _⟩
  obtain ⟨π,path⟩ := route L.trial.clear mk
  exact one_path L.trial.nn (rotate_old L.paid) (L.alternate_parts hz).shift
    (fun i => (old i).swap.reverse) path
    (fix_source path L.psource (distinct L.paid).2.1.symm)
    (fix_source path L.tsource (distinct L.paid).2.2.symm) bid.le
    (old p).swap.reverse
    ⟨heads_of_ge L.trial.nn za,ph,self_heads L.trial.nn t _⟩

theorem cross_old (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hz : z ∈ O t) (i : I) :
    Buys v (insert g ((O t).erase z)) {h,z} (insert u (O p)) i (value v i (O i)) :=
  ⟨L.alternate_guard (L.first_cut mixed).2.2 hz i,
    pair_heads L.trial.nn (L.paid.paid i h L.highest.label)
      (L.paid.paid i z ((L.paid.active t (by simp)).2 hz)),
    pad_heads L.trial.nn L.pair (L.psource i) (mixed i)⟩

theorem cross_earns (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hz : z ∈ O t) (order : Order p m r e) :
    Buys v (insert g ((O t).erase z)) {h,z} (insert u (O p)) e
      (value v e (insert u (O p))) := by
  rcases order with ⟨_,em⟩|⟨_,ep⟩
  · rw [em];exact L.head_at_m mixed hz
  · rw [ep];exact (L.cross_old mixed hz p).mono (mono_value L.trial.nn p (subset_insert _ _))

theorem X_outside (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) (other : value v i (O i) < value v i {h,z}) :
    ¬ Walk (Arrow v O) t i := by
  intro ti
  obtain ⟨σ,first⟩ := route L.trial.clear mk
  obtain ⟨τ,second⟩ := route L.trial.clear ti
  have nt := (L.alternate_prices (L.mixed_if_source msrc) hz bid).1
  have ng : g ∉ (O t).erase z := fun he => L.spare.free t (mem_erase.mp he).2
  have size : 2 ≤ (insert g ((O t).erase z)).card := by
    rw [card_insert_of_notMem ng,card_erase_of_mem hz,L.triple]; decide
  have arr := (crossed L.pad_parts hz L.hg).trim size (card_pair (L.not_top hz)).ge
    L.pair.ge (subset_insert u (O p))
  have new : Selected v C rank {m,t,p} O := ⟨(show Order p m m p from Or.inr ⟨rfl,rfl⟩).paid
    L.paid,L.trial.best⟩
  exact two_counter new arr (fun a => ⟨L.Z_guard msrc hz a,
    (L.cross_old (L.mixed_if_source msrc) hz a).2.1,L.paid.efx a p⟩)
    first second nt (fix_source first L.psource (distinct L.paid).2.1.symm)
    (fix_source second L.psource (distinct L.paid).1.symm) bid other.le le_rfl

/-- When X and Z both have outside strict buyers, t alone forces an
E head above both complete offers. We need no support-class lemma. -/
theorem high_E (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (other : value v i (O i) < value v i {h,z}) (outside : ¬ Walk (Arrow v O) t i) :
    ∃ y ∈ insert u (O p),
      max (value v t {h,z}) (value v t (insert g ((O t).erase z))) <
        value v t ((insert u (O p)).erase y) := by
  by_contra miss
  have ph : Heads v t (insert u (O p))
      (max (value v t {h,z}) (value v t (insert g ((O t).erase z)))) :=
    fun y hy => le_of_not_gt (fun hi => miss ⟨y,hy,hi⟩)
  have S := crossed L.pad_parts hz L.hg
  have old := L.cross_old mixed hz
  apply L.trial.no
  rcases le_total (value v t {h,z}) (value v t (insert g ((O t).erase z))) with xz|zx
  · rw [max_eq_right xz] at ph
    obtain ⟨r,e,σ,order,path,fix⟩ := L.suffix outside
    have rt := (distinct (order.paid L.paid)).1
    exact one_path L.trial.nn (tail_swap (order.paid L.paid)) S.reverse.swap
      (fun a => (old a).reverse.swap) path fix (fix_source path L.tsource rt)
      other.le (L.cross_earns mixed hz order).reverse.swap
      ⟨heads_of_ge L.trial.nn xz,ph,self_heads L.trial.nn t _⟩
  · rw [max_eq_left zx] at ph
    obtain ⟨r,e,σ,order,path,fix⟩ := L.suffix (L.alternate_prices mixed hz bid).1
    have rt := (distinct (order.paid L.paid)).1
    exact one_path L.trial.nn (tail_swap (order.paid L.paid)) S.swap.reverse.swap
      (fun a => (old a).swap.reverse.swap) path fix (fix_source path L.tsource rt)
      bid.le (L.cross_earns mixed hz order).swap.reverse.swap
      ⟨heads_of_ge L.trial.nn zx,ph,self_heads L.trial.nn t _⟩

/-- An h+z request has m as an origin. Otherwise the p and m suffixes
would be jointly usable while t buys the high E ticket. -/
theorem X_origin (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) (other : value v i (O i) < value v i {h,z}) :
    Walk (Arrow v O) m i ∧ ¬ Walk (Arrow v O) t i := by
  have nt := L.X_outside msrc hz bid mk other
  refine ⟨?_,nt⟩
  by_contra nm
  have pi := (L.origins i).resolve_right (fun h' => h'.elim nt nm)
  obtain ⟨σ,first⟩ := route L.trial.clear pi
  obtain ⟨τ,second⟩ := route L.trial.clear mk
  have mixed := L.mixed_if_source msrc
  obtain ⟨y,_,high⟩ := L.high_E mixed hz bid other nt
  have bound := high.le.trans (mono_value L.trial.nn t (erase_subset y (insert u (O p))))
  have old := L.cross_old mixed hz
  exact L.trial.no (duet L.trial.nn (tail_swap L.paid) (crossed L.pad_parts hz L.hg).swap
    (fun a => (old a).swap) L.trial.clear first second nm
    (fix_source first L.tsource (distinct L.paid).1)
    (fix_source second L.tsource (distinct L.paid).2.2.symm)
    ((old i).swap.mono other.le) ((old k).swap.mono bid.le)
    ⟨heads_of_ge L.trial.nn ((le_max_left _ _).trans bound),
      heads_of_ge L.trial.nn ((le_max_right _ _).trans bound),self_heads L.trial.nn t _⟩)

theorem opposite (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) :
    (∃ i, value v i (O i) < value v i {h,z} ∧
      Walk (Arrow v O) m i ∧ ¬ Walk (Arrow v O) t i) ∧
    ∃ y ∈ insert u (O p),
      max (value v t {h,z}) (value v t (insert g ((O t).erase z))) <
        value v t ((insert u (O p)).erase y) := by
  obtain ⟨i,other⟩ := L.demand_X msrc hz bid mk
  have origin := L.X_origin msrc hz bid mk other
  exact ⟨⟨i,other,origin⟩,L.high_E (L.mixed_if_source msrc) hz bid other origin.2⟩

end TwoLow
#print axioms TwoLow.demand_X
#print axioms TwoLow.X_origin
#print axioms TwoLow.opposite
end
end EFXNPlusFive.CommonTopMenu

