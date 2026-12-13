import EFXNPlusFive.CommonInner
import EFXNPlusFive.CommonTopSuffix

/-! Exact two-root suffix for the inside-cone remount. The unused root
retains its position, while all nonterminal rows are weakly improved.
The alternate starts at m whenever the t path could pass through m. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I]
variable {v : I → G → ℝ} {O : I → Finset G} {t m k : I}

omit [DecidableEq G] in
theorem inner_route_two (clr : Clear (Arrow v O)) (tm : t ≠ m)
    (homeM : Home v O t m) (hk : Home v O t k) :
    ∃ (r e : I) (τ : Equiv.Perm I), Order t m r e ∧
      Route (Arrow v O) r k τ ∧ τ e = e ∧ (∀ i, ¬ Home v O t i → τ i = i) ∧
      (∀ i, i ≠ k → value v i (O i) ≤ value v i (O (τ i))) := by
  have assemble (r e : I) (ord : Order t m r e) (inside : Home v O t r)
      (τ : Equiv.Perm I) (rt : Route (Arrow v O) r k τ) (fix : τ e = e) :
      ∃ (r e : I) (τ : Equiv.Perm I), Order t m r e ∧
        Route (Arrow v O) r k τ ∧ τ e = e ∧
        (∀ i, ¬ Home v O t i → τ i = i) ∧
        (∀ i, i ≠ k → value v i (O i) ≤ value v i (O (τ i))) := by
    refine ⟨r,e,τ,ord,rt,fix,?_,?_⟩
    · intro i out
      by_contra moved
      exact out (inside.trans (rt.along i moved).1)
    intro i ik
    rcases rt.loose i ik with eq|go
    · rw [eq]
    exact go.le
  by_cases mk : Home v O m k
  · obtain ⟨τ,rt⟩ := route clr mk
    apply assemble m t (Or.inr ⟨rfl,rfl⟩) homeM τ rt
    by_contra moved
    have mt := (rt.along t moved).1
    cases mt with
    | refl => exact tm rfl
    | tail first edge => exact no_loop clr (homeM.trans first) edge
  obtain ⟨τ,rt⟩ := route clr hk
  apply assemble t m (Or.inl ⟨rfl,rfl⟩) .refl τ rt
  by_contra moved
  exact mk (rt.along m moved).2

#print axioms inner_route_two

end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint
variable {G : Type*} [DecidableEq G]

/-- Exact disjoint residual accounting of the two-root return. The
retained ticket D and the proposed high pair K are removed first.
One fresh core label pads h and another pads the exterior bare z.
No former atom of m's pair is counted twice. -/
theorem inner_residual {C D K : Finset G} {h : G}
    (eight : C.card = 8) (ds : D ⊆ C) (ks : K ⊆ C) (hc : h ∈ C)
    (dis : Disjoint D K) (hd : h ∉ D) (hk : h ∉ K)
    (sz : D.card = 2 ∨ D.card = 3) (kp : K.card = 2) :
    ∃ a ∈ C \ (insert h (D ∪ K)), ∃ b ∈ C \ (insert h (D ∪ K)),
      a ≠ b ∧ ((C \ (insert h (D ∪ K))).erase a |>.erase b).card = 3 - D.card := by
  let R := C \ (insert h (D ∪ K))
  have hh : h ∉ D ∪ K := by simp [hd,hk]
  have sub : insert h (D ∪ K) ⊆ C := insert_subset hc (union_subset ds ks)
  have rc : R.card = 5 - D.card := by
    change (C \ (insert h (D ∪ K))).card = _
    rw [card_sdiff_of_subset sub, card_insert_of_notMem hh,
      card_union_of_disjoint dis, kp, eight]
    omega
  have atLeast : 2 ≤ R.card := by rcases sz with e|e <;> omega
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < R.card)
  have alt := card_erase_of_mem ha
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (R.erase a).card)
  have bR := (mem_erase.mp hb).2
  refine ⟨a,ha,b,bR,(mem_erase.mp hb).1.symm,?_⟩
  change ((R.erase a).erase b).card = _
  rw [card_erase_of_mem hb,alt,rc]
  omega

#print axioms inner_residual
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I]
variable {v : I → G → ℝ} {O : I → Finset G} {t m k : I}

omit [DecidableEq G] in
/-- Replace the two old root slots by chosen physical pairs.
Every other R row keeps its genuine old bundle or moves up an
old strict path. Exterior rows stay exactly put. -/
theorem inner_remount (clr : Clear (Arrow v O)) (tm : t ≠ m)
    (homeM : Home v O t m) (hk : Home v O t k) (K H : Finset G) :
    ∃ (r e : I) (τ : Equiv.Perm I) (B : I → Finset G),
      Order t m r e ∧ Route (Arrow v O) r k τ ∧ τ e = e ∧
      B = (swapIn (swapIn O r K) e H) ∘ τ ∧ B k = K ∧ B e = H ∧
      (∀ i, ¬ Home v O t i → B i = O i) ∧
      (∀ i, i ≠ k → i ≠ e → value v i (O i) ≤ value v i (B i)) := by
  obtain ⟨r,e,τ,ord,rt,fix,out,gain⟩ := inner_route_two clr tm homeM hk
  have re : r ≠ e := by rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> aesop
  have ir : Home v O t r := by
    rcases ord with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .refl
    exact homeM
  have ie : Home v O t e := by
    rcases ord with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact homeM
    exact .refl
  refine ⟨r,e,τ,_,ord,rt,fix,rfl,?_,?_,?_,?_⟩
  · simp [Function.comp_apply,rt.endslot,swapIn,re]
  · simp [Function.comp_apply,fix,swapIn]
  · intro i hi
    have ner : i ≠ r := fun eq => hi (eq.symm ▸ ir)
    have nee : i ≠ e := fun eq => hi (eq.symm ▸ ie)
    simp [Function.comp_apply,swapIn,out i hi,ner,nee]
  intro i ik ine
  have ner : τ i ≠ r := fun eq => ik (τ.injective (eq.trans rt.endslot.symm))
  have nee : τ i ≠ e := fun eq => ine (τ.injective (eq.trans fix.symm))
  simpa [Function.comp_apply,swapIn,ner,nee] using gain i ik

#print axioms inner_remount
end EFXNPlusFive.CommonTopMenu
