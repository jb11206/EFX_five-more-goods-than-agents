import EFXNPlusFive.CommonRetained
import EFXNPlusFive.CommonTopBare

/-!
# Exact stock of a pad release

A paid pose has three active slots before one exterior singleton is
padded. The resulting deck either covers every label once or has four
actual pairs and seats all labels outside the extended core singly.
-/
namespace EFXNPlusFive.CommonReach
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk Clear)
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q M : Finset G} {O A B : I → Finset G}
  {h x z : G} {p d m s i : I} {rank : I → ℕ} {σ : Equiv.Perm I}

structure Setup (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p d m : I) (h : G) : Prop where
  state : Trial v C rank {p,d,m} O
  top : Highest v C h
  inside : Home v O d m
  two : (O m).card = 2

structure Stock (C P Q M : Finset G) (x : G) : Prop where
  patch : Patch C P Q M
  xc : x ∈ C
  left : x ∉ P
  middle : x ∉ Q
  right : x ∉ M
  final : (P.card = 2 ∧ Q.card = 2 ∧ M.card = 2) ∨ Parts C P (insert x Q) M

/-- A physical inventory admitting either literal completion or the
paid-four alternative. It can subsequently be permuted arbitrarily. -/
structure Ledger (C : Finset G) (A : I → Finset G) : Prop where
  unique : ∀ i j z, z ∈ A i → z ∈ A j → i = j
  result : (∀ z, ∃ i, z ∈ A i) ∨
    ∃ U : Finset I, U.card = 4 ∧ (∀ i ∈ U, (A i).card = 2 ∧ A i ⊆ C) ∧
      (∀ i ∉ U, ∃ y, y ∉ C ∧ A i = {y}) ∧ (∀ y ∉ C, ∃ i, y ∈ A i)

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem Ledger.permute (l : Ledger C A) (τ : Equiv.Perm I) : Ledger C (A ∘ τ) := by
  refine ⟨fun i j y hi hj => τ.injective (l.unique _ _ y hi hj),?_⟩
  rcases l.result with full|⟨U,num,pair,bare,out⟩
  · left
    intro y
    obtain ⟨i,hi⟩ := full y
    exact ⟨τ.symm i,by simpa using hi⟩
  have mem (i : I) : i ∈ U.map τ.symm.toEmbedding ↔ τ i ∈ U := by
    constructor
    · intro h'
      obtain ⟨j,hj,eq⟩ := mem_map.mp h'
      rw [← eq];simpa using hj
    exact fun h' => mem_map.mpr ⟨τ i,h',τ.symm_apply_apply i⟩
  refine .inr ⟨U.map τ.symm.toEmbedding,by rw [card_map,num],
    fun i hi => pair _ ((mem i).mp hi),fun i hi => bare _ (fun a => hi ((mem i).mpr a)),?_⟩
  intro y yc
  obtain ⟨i,hi⟩ := out y yc
  exact ⟨τ.symm i,by simpa using hi⟩

omit [Fintype I] [DecidableEq I] in
theorem Ledger.finish (l : Ledger C A) (no : ¬ ∃ f : OwnerMap I G, IsEFX v f)
    (no4 : ¬ ∃ C' U B, PaidFour v C' U B) (efx : LiteralEFX v A)
    (bank : Bank v C A) : False := by
  rcases l.result with full|⟨U,num,pair,bare,out⟩
  · exact no (exists_efx_of_bundles v A full l.unique efx)
  exact no4 ⟨C,U,A,num,pair,bare,out,l.unique,bank⟩

/-- First replace the vacant slot d by Q and add x to the bare receipt
at s, before choosing who will ultimately take either slot. -/
def padded (A : I → Finset G) (d s : I) (Q : Finset G) (z x : G) : I → Finset G :=
  Function.update (Function.update A d Q) s {z,x}

omit [Fintype I] [Fintype G] in
theorem ledger_of_pad {U : Finset I} (deck : Deck C U B) (fresh : ∀ i, x ∉ B i)
    (xc : x ∈ C) (zc : z ∉ C) (old : B s = {z})
    (alt : (∀ i ∈ U, (B i).card = 2) ∨ ∀ y, y ≠ x → ∃ i, y ∈ B i) :
    Ledger (insert z C) (Function.update B s {z,x}) := by
  let F := Function.update B s ({z,x} : Finset G)
  have fs : F s = {z,x} := Function.update_self ..
  have keep (i : I) (is' : i ≠ s) : F i = B i := Function.update_of_ne is' _ _
  have sub (i : I) : B i ⊆ F i := by
    by_cases is' : i = s
    · rw [is',fs,old];simp
    rw [keep i is']
  have zu : z ∈ B s := by rw [old];simp
  have zx : z ≠ x := fun e => zc (e.symm ▸ xc)
  have su : s ∉ U := fun h' => zc ((deck.multiple _ h').2 zu)
  have atS (i : I) (y : G) (hy : y ∈ F i) (ys : y ∈ F s) : i = s := by
    by_contra off
    rw [keep _ off] at hy
    rw [fs,mem_insert,mem_singleton] at ys
    rcases ys with rfl|rfl
    · exact off (deck.unique _ _ _ hy zu)
    exact fresh i hy
  change Ledger (insert z C) F
  constructor
  · intro i j y hi hj
    by_cases is' : i = s
    · subst i; exact (atS _ _ hj hi).symm
    by_cases js : j = s
    · subst j; exact atS _ _ hi hj
    rw [keep i is'] at hi
    rw [keep j js] at hj
    exact deck.unique i j y hi hj
  rcases alt with pair|cover
  · right
    refine ⟨insert s U,by rw [card_insert_of_notMem su,deck.three],?_,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with e|iu
      · rw [e,fs]
        exact ⟨card_pair zx,insert_subset (mem_insert_self _ _)
          (singleton_subset_iff.mpr (mem_insert_of_mem xc))⟩
      rw [keep i (fun e => su (e ▸ iu))]
      exact ⟨pair i iu,(deck.multiple i iu).2.trans (subset_insert _ _)⟩
    · intro i hi
      have is' : i ≠ s := fun e => hi (by simp [e])
      obtain ⟨a,ac,eq⟩ := deck.bare i (fun h' => hi (mem_insert_of_mem h'))
      have az : a ≠ z := fun e => is' (deck.unique i s z (by rw [eq,e];simp) zu)
      exact ⟨a,by simp [az,ac],(keep _ is').trans eq⟩
    intro y yc
    obtain ⟨i,hi⟩ := deck.outside y (fun a => yc (mem_insert_of_mem a))
    exact ⟨i,sub i hi⟩
  left
  intro y
  by_cases yx : y = x
  · exact ⟨s,by rw [fs,yx];simp⟩
  obtain ⟨i,hi⟩ := cover y yx
  exact ⟨i,sub i hi⟩

namespace Setup
variable (a : Setup v C rank O p d m h)
include a

theorem cap (i : I) : v i h ≤ value v i (O i) := a.state.paid.paid i h a.top.label

theorem pair_heads_at {T : Finset G} (sub : T ⊆ C) (card : T.card = 2) (i : I) :
    Heads v i T (v i h) := by
  obtain ⟨y,z,_,eq⟩ := card_eq_two.mp card
  rw [eq] at sub ⊢
  exact pair_heads a.state.nn (a.top.best i y (sub (by simp))) (a.top.best i z (sub (by simp)))

theorem M_heads (i : I) : Heads v i (O m) (v i h) :=
  a.pair_heads_at (a.state.paid.active m (by simp)).2 a.two i

/-- Applied to the physically named pose, including its current bare
slot, not a choice of singleton by equal numerical value. -/
theorem ledger (pose : Pose v O p d m P (O m) A σ)
    (stock : Stock C P Q (O m) x) (sd : s ≠ d) (zc : z ∉ C) (old : A s = {z}) :
    Ledger (insert z C) (padded A d s Q z x) := by
  let R := board O p d m P Q (O m)
  let B := Function.update A d Q
  have placed : B = R ∘ σ := by
    funext i
    by_cases eq : i = d
    · rw [eq,Function.comp_apply]
      change Function.update A d Q d = board O p d m P Q (O m) (σ d)
      rw [pose.placed a.state.paid Q,Function.update_self]
    exact (Function.update_of_ne eq _ _).trans (pose.occupied Q eq).symm
  have base : Deck C {p,d,m} R := stock.patch.deck_new a.state.paid
  have current : Deck C (({p,d,m} : Finset I).map σ.symm.toEmbedding) B := by
    rw [placed]
    exact base.permute σ
  have active (i : I) (hi : i ∈ ({p,d,m} : Finset I)) : x ∉ R i := by
    obtain ⟨pd,pm,dm⟩ := CommonTopMenu.distinct a.state.paid
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with ip|id'|im
    · simpa [R,board,ip] using stock.left
    · simpa [R,board,id',pd.symm] using stock.middle
    simpa [R,board,im,pm.symm,dm.symm] using stock.right
  have fresh (i : I) : x ∉ B i := by
    rw [placed,Function.comp_apply]
    intro hx
    exact active _ ((base.where_active _ hx).mp stock.xc) hx
  change Ledger (insert z C) (Function.update B s {z,x})
  apply ledger_of_pad current fresh stock.xc zc ((Function.update_of_ne sd _ _).trans old)
  obtain ⟨pd,pm,dm⟩ := CommonTopMenu.distinct a.state.paid
  rcases stock.final with ⟨pc,qc,mc⟩|parts
  · left
    intro i hi
    obtain ⟨j,hj,e⟩ := mem_map.mp hi
    have eq : σ i = j := by rw [← e]; simp
    rw [placed,Function.comp_apply,eq]
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with jp|jd|jm
    · simpa [R,board,jp] using pc
    · simpa [R,board,jd,pd.symm] using qc
    simpa [R,board,jm,pm.symm,dm.symm] using mc
  right
  intro y yx
  obtain ⟨j,hj⟩ := (pose.full a.state.paid parts).1 y
  by_cases jd : j = d
  · rw [jd,Function.update_self] at hj
    exact ⟨d,by rw [show B d = Q from Function.update_self ..];exact (mem_insert.mp hj).resolve_left yx⟩
  refine ⟨j,?_⟩
  rw [show B j = A j from Function.update_of_ne jd _ _]
  rwa [Function.update_of_ne jd] at hj

end Setup

#print axioms Setup.ledger
end EFXNPlusFive.CommonReach
