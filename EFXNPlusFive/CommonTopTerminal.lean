import EFXNPlusFive.CommonTopHighP
import Mathlib.Combinatorics.Hall.Finite

/-! A terminal Hall obstruction on physical packets.  The matching pays
actual deletion heads, not arbitrary additional floors. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A : I → Finset G} {X : Finset I} {d : I}

/-- Buyer i can receive packet B while paying every literal deletion. -/
def Fits (v : I → G → ℝ) (A : I → Finset G) (i : I) (B : Finset G) : Prop :=
  ∀ j, Heads v i (A j) (value v i B)

/-- t indexes the last pool; the other labels index current receipts. -/
structure Terminal (v : I → G → ℝ) (A : I → Finset G) (t : I) : Prop where
  cover : ∀ x, ∃ i, x ∈ A i
  unique : ∀ i j x, x ∈ A i → x ∈ A j → i = j
  seats : ∀ i, i ≠ t → Fits v A i (A i)
  start : ∃ i, Fits v A i (A t)

/-- Hall failure viewed in the original slot labels, before moving seats. -/
structure Defect (v : I → G → ℝ) (A : I → Finset G) (t : I) (X : Finset I) : Prop where
  pool : t ∈ X
  closed : ∀ j ∈ X, ∀ i, Fits v A i (A j) → i ∈ X.erase t

namespace Terminal
variable (Q : Terminal v A t)
include Q

theorem defect (no : ¬ ∃ a : OwnerMap I G, IsEFX v a) :
    ∃ X, Defect v A t X := by
  classical
  let N : I → Finset I := fun j => univ.filter fun i => Fits v A i (A j)
  have mem (i j : I) : i ∈ N j ↔ Fits v A i (A j) := by simp [N]
  by_cases h : ∀ Y : Finset I, Y.card ≤ (Y.biUnion N).card
  · obtain ⟨f,fi,fe⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp h
    let e := Equiv.ofBijective f ⟨fi,Finite.injective_iff_surjective.mp fi⟩
    have good (i : I) : Fits v A i (A (e.symm i)) := by
      have hi : Fits v A (e (e.symm i)) (A (e.symm i)) :=
        (mem _ _).mp (fe (e.symm i))
      rwa [e.apply_symm_apply] at hi
    exfalso
    apply no
    apply exists_efx_of_bundles v (fun i => A (e.symm i))
    · intro y
      obtain ⟨j,hj⟩ := Q.cover y
      exact ⟨e j,by simpa using hj⟩
    · exact fun i j y hi hj => e.symm.injective (Q.unique _ _ y hi hj)
    exact fun i j y hy => good i (e.symm j) y hy
  push Not at h
  obtain ⟨X,hh⟩ := h
  have sub : X.erase t ⊆ X.biUnion N := by
    intro i hi
    obtain ⟨ne,m⟩ := mem_erase.mp hi
    exact mem_biUnion.mpr ⟨i,m,(mem i i).mpr (Q.seats i ne)⟩
  have ht : t ∈ X := by
    by_contra h'
    rw [erase_eq_of_notMem h'] at sub
    exact not_lt_of_ge (card_le_card sub) hh
  have eq : X.erase t = X.biUnion N := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem ht];omega)
  exact ⟨X,ht,fun j hj i h' => eq.symm ▸ mem_biUnion.mpr ⟨j,hj,(mem i j).mpr h'⟩⟩

end Terminal

namespace Defect
variable (D : Defect v A t X)
include D

/- A reached receipt covering all heads outside X brings its buyer
into X.  Heads inside X are paid by that row's own dearest reached packet. -/
omit [Fintype I] [Fintype G] in
theorem pull (nn : ∀ i g, 0 ≤ v i g) (hj : j ∈ X)
    (heads : ∀ y, y ∉ X → Heads v i (A y) (value v i (A j))) : i ∈ X.erase t := by
  obtain ⟨l,hl,great⟩ := exists_max_image X (fun w => value v i (A w)) ⟨j,hj⟩
  apply D.closed l hl
  intro y x hx
  by_cases hy : y ∈ X
  · exact (mono_value nn i (erase_subset _ _)).trans (great y hy)
  exact (heads y hy x hx).trans (great j hj)

omit [Fintype I] [Fintype G] in
theorem at_hole (nn : ∀ i g, 0 ≤ v i g) (hj : j ∈ X)
    (heads : ∀ y, y ∉ X → Heads v t (A y) (value v t (A j))) : False :=
  notMem_erase _ _ (D.pull nn hj heads)

end Defect

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

/-- If all non-pool heads are paid at old prices, some two distinct
reached slots must contain only core labels. This remains true when
a bare label has acquired one or more pads: it is enough to contain
the original singleton, not to be equal to it. -/
theorem two_interiors (Q : Terminal v A t) (D : Defect v A t X)
    (old : ∀ i j, j ≠ t → Heads v i (A j) (value v i (O i))) :
    ∃ j ∈ X, ∃ k ∈ X, j ≠ k ∧ A j ⊆ C ∧ A k ⊆ C := by
  classical
  by_contra bad
  let S := X.filter fun j => ¬ A j ⊆ C
  have small : (X \ S).card ≤ 1 := by
    have mem (j) (hj : j ∈ X \ S) : j ∈ X ∧ A j ⊆ C := by
      obtain ⟨inX,out⟩ := mem_sdiff.mp hj
      exact ⟨inX,by_contra fun neg => out (mem_filter.mpr ⟨inX,neg⟩)⟩
    apply card_le_one.mpr
    intro j hj k hk
    exact by_contra fun ne => bad ⟨j,(mem _ hj).1,k,(mem _ hk).1,ne,
      (mem _ hj).2,(mem _ hk).2⟩
  have rep (j : ↥S) : ∃ l, l ∉ ({p,t,m} : Finset I) ∧ ∃ x ∈ A j, O l = {x} := by
    obtain ⟨x,hx,hc⟩ := not_subset.mp (mem_filter.mp j.2).2
    obtain ⟨l,hl⟩ := L.paid.outside x hc
    have out : l ∉ ({p,t,m} : Finset I) := fun hi => hc ((L.paid.active l hi).2 hl)
    obtain ⟨q,_,he⟩ := L.paid.bare l out
    rw [he,mem_singleton] at hl
    exact ⟨l,out,x,hx,by rw [he,hl]⟩
  choose f hf using rep
  have inj : Function.Injective f := by
    intro j k eq
    obtain ⟨x,hx,ex⟩ := (hf j).2
    obtain ⟨y,hy,ey⟩ := (hf k).2
    rw [eq,ey,singleton_inj] at ex
    exact Subtype.ext (Q.unique _ _ x hx (ex ▸ hy))
  have enter (j : ↥S) (i) (hi : value v i (O i) ≤ value v i (O (f j))) :
      i ∈ X.erase t := by
    apply D.pull L.trial.nn (mem_filter.mp j.2).1
    intro y hy x hx
    obtain ⟨q,hq,eq⟩ := (hf j).2
    apply (old i y (fun e => hy (e ▸ D.pool)) x hx).trans
    apply hi.trans
    rw [eq,value,sum_singleton]
    exact atom_le L.trial.nn i hq
  have sub : S.attach.image f ⊆ X.erase t := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact enter j _ le_rfl
  have all : S.attach.image f = X.erase t := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective _ inj,card_attach,card_erase_of_mem D.pool]
    have card := card_sdiff_add_card_eq_card (show S ⊆ X from filter_subset _ _)
    omega
  obtain ⟨i,hi⟩ := Q.start
  obtain ⟨l,hl,src⟩ := L.trial.clear (X.erase t) ⟨i,D.closed t D.pool i hi⟩
  rw [← all] at hl
  obtain ⟨j,_,rfl⟩ := mem_image.mp hl
  apply (hf j).1
  apply L.trial.source_active
  intro i
  exact le_of_not_gt (fun hab => src i (enter j i hab.le) hab)

/-- Of three possible core slots, exclude one using only non-pool
heads at t. Both of the others must then belong to the deficient set. -/
theorem two_exits (Q : Terminal v A t) (D : Defect v A t X)
    (old : ∀ i j, j ≠ t → Heads v i (A j) (value v i (O i)))
    (slots : ∀ j, A j ⊆ C → j = d ∨ j = e ∨ j = r)
    (price : ∀ j, j ≠ t → Heads v t (A j) (value v t (A d))) :
    e ∈ X ∧ r ∈ X := by
  have out : d ∉ X := fun hd =>
    D.at_hole L.trial.nn hd (fun j hj => price j (fun eq => hj (eq ▸ D.pool)))
  obtain ⟨j,hj,k,hk,ne,cj,ck⟩ := L.two_interiors Q D old
  have which (i) (hi : i ∈ X) (ci : A i ⊆ C) : i = e ∨ i = r :=
    (slots i ci).resolve_left (fun eq => out (eq ▸ hi))
  rcases which j hj cj with rfl|rfl <;> rcases which k hk ck with zk|zk
  · exact False.elim (ne zk.symm)
  · exact ⟨hj,zk ▸ hk⟩
  · exact ⟨zk ▸ hk,hj⟩
  exact False.elim (ne zk.symm)

/-- [939] first terminal obstruction. The distinguished slots are
P, a packet carrying h, and the only possible non-pool packet with
heads above h. The last pool itself need not satisfy such a bound. -/
theorem high_terminal (Q : Terminal v A t)
    (old : ∀ i j, j ≠ t → Heads v i (A j) (value v i (O i)))
    (slots : ∀ j, A j ⊆ C → j = d ∨ j = e ∨ j = r)
    (price : ∀ j, j ≠ t → Heads v t (A j) (value v t (A d)))
    (bear : h ∈ A e) (cap : ∀ j, j ≠ t → j ≠ r → Heads v t (A j) (v t h)) :
    False := by
  obtain ⟨X,D⟩ := Q.defect L.trial.no
  obtain ⟨he,hr⟩ := L.two_exits Q D old slots price
  apply D.at_hole L.trial.nn he
  intro j hj y hy
  exact (cap j (fun eq => hj (eq ▸ D.pool)) (fun eq => hj (eq ▸ hr)) y hy).trans
    (atom_le L.trial.nn t bear)

/-- [980] alternative terminal test. At the holder d, one of the
other packets e or r must cover the heads outside the reached set.
Here there is no assumption about who held these packets originally. -/
theorem tandem_terminal (Q : Terminal v A t)
    (old : ∀ i j, j ≠ t → Heads v i (A j) (value v i (O i)))
    (slots : ∀ j, A j ⊆ C → j = d ∨ j = e ∨ j = r)
    (price : ∀ j, j ≠ t → Heads v t (A j) (value v t (A d)))
    (cap : ∀ j, j ≠ t → j ≠ e → j ≠ r →
      Heads v d (A j) (max (value v d (A e)) (value v d (A r)))) : False := by
  obtain ⟨X,D⟩ := Q.defect L.trial.no
  obtain ⟨he,hr⟩ := L.two_exits Q D old slots price
  have hd : d ∈ X.erase t := by
    have head (j) (hj : j ∉ X) := cap j (fun eq => hj (eq ▸ D.pool))
      (fun eq => hj (eq ▸ he)) (fun eq => hj (eq ▸ hr))
    rcases le_total (value v d (A e)) (value v d (A r)) with le|le
    · apply D.pull L.trial.nn hr
      intro j hj
      simpa only [max_eq_right le] using head j hj
    apply D.pull L.trial.nn he
    intro j hj
    simpa only [max_eq_left le] using head j hj
  exact D.at_hole L.trial.nn (mem_erase.mp hd).2
    (fun j hj => price j (fun eq => hj (eq ▸ D.pool)))

#print axioms tandem_terminal
#print axioms two_interiors
#print axioms high_terminal

end TwoLow
end
end EFXNPlusFive.CommonTopMenu
