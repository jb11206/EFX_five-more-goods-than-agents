import EFXNPlusFive.ExchangeSale
import EFXNPlusFive.ProtectedThree

/-!
# Actual paths and invariant row sets in a paid article market
The activated slots are labels of physical packets, not fictitious
endpoints. Reachability follows from matched singletons at true old
prices; an untouched slot does not count as a strict step.
-/
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Exchange
open Finset Quartet Homogeneous
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [DecidableEq I]
  {D L K : Finset I} {σ τ : Equiv.Perm I} {E : I → I → Prop}
  {i j k r t w a b : I}

structure Chains (E : I → I → Prop) (D K : Finset I) (σ : Equiv.Perm I) : Prop where
  fixed : Within D σ
  step : ∀ i ∈ D, σ i ∉ K → σ i = i ∨ E i (σ i)

namespace Chains
variable (s : Chains E D K σ)
include s

theorem suffix (rd : r ∈ D) (used : r ∈ K ∨ σ r ≠ r)
    (clr : Clear E) : ∃ t ∈ D, Walk E r t ∧ σ t ∈ K := by
  classical
  by_contra! no
  let L := D.filter fun i => Walk E r i
  have rl : r ∈ L := mem_filter.mpr ⟨rd,.refl⟩
  have maps (i : I) (il : i ∈ L) : σ i ∈ L := by
    obtain ⟨id,ri⟩ := mem_filter.mp il
    refine mem_filter.mpr ⟨s.fixed.mem id,?_⟩
    rcases s.step _ id (no _ id ri) with eq|edge
    · rwa [eq]
    · exact ri.tail edge
  have old := (closed_iff σ L maps (σ.symm r)).mp (by simpa using rl)
  obtain ⟨od,ro⟩ := mem_filter.mp old
  have notK := no _ od ro
  rw [σ.apply_symm_apply] at notK
  have ne : σ r ≠ r := used.resolve_left notK
  rcases s.step _ od (by simpa using notK) with eq|edge
  · rw [σ.apply_symm_apply] at eq
    exact ne (σ.eq_symm_apply.mp eq)
  · rw [σ.apply_symm_apply] at edge
    exact no_loop clr ro edge

theorem origin (td : t ∈ D) (used : σ t ∈ K ∨ σ t ≠ t)
    (clr : Clear E) : ∃ r ∈ K, r ∈ D ∧ Walk E r t := by
  classical
  let L := D.filter fun i => Walk E i t ∧ (σ i ∈ K ∨ σ i ≠ i)
  have tl : t ∈ L := mem_filter.mpr ⟨td,.refl,used⟩
  obtain ⟨r,rl,first⟩ := clr L ⟨t,tl⟩
  obtain ⟨rd,rt,moved⟩ := mem_filter.mp rl
  refine ⟨r,?_,rd,rt⟩
  by_contra rk
  have od := s.fixed.symm.mem rd
  have ne : σ (σ.symm r) ≠ σ.symm r := by
    intro eq
    rw [σ.apply_symm_apply] at eq
    have same : σ r = r := σ.eq_symm_apply.mp eq
    exact rk (same ▸ moved.resolve_right (not_not.mpr same))
  have edge := (s.step _ od (by simpa using rk)).resolve_left ne
  rw [σ.apply_symm_apply] at edge
  exact first _ (mem_filter.mpr ⟨od,.head edge rt,Or.inr ne⟩) edge

theorem buyer (kd : k ∈ D) (kk : k ∈ K) (clr : Clear E) :
    ∃ r ∈ K, r ∈ D ∧ Walk E r (σ.symm k) :=
  s.origin (s.fixed.symm.mem kd) (Or.inl (by simpa using kk)) clr

theorem initial (kd : k ∈ D) (kk : k ∈ K) (clr : Clear E) :
    ∃ a ∈ K, a ∈ D ∧ Walk E k (σ.symm a) := by
  obtain ⟨t,td,kt,tk⟩ := s.suffix kd (Or.inl kk) clr
  exact ⟨σ t,tk,s.fixed.mem td,by simpa using kt⟩

theorem endpoint (id : i ∈ D) (move : σ i ≠ i) (clr : Clear E) :
    ∃ a ∈ K, a ∈ D ∧ Walk E i (σ.symm a) := by
  obtain ⟨t,td,kt,tk⟩ := s.suffix id (Or.inr move) clr
  exact ⟨σ t,tk,s.fixed.mem td,by simpa using kt⟩

theorem closed (sub : L ⊆ D) (forward : ∀ i ∈ L, ∀ j ∈ D, E i j → j ∈ L)
    (article : ∀ i ∈ K, i ∈ D → σ.symm i ∈ L → i ∈ L) :
    ∀ i ∈ L, σ i ∈ L := by
  intro i il
  have id := sub il
  by_cases active : σ i ∈ K
  · exact article _ active (s.fixed.mem id) (by simpa using il)
  rcases s.step _ id active with eq|edge
  · rwa [eq]
  · exact forward _ il _ (s.fixed.mem id) edge

end Chains

variable {v : I → G → ℝ} {A B : I → Finset G} {ρ : I}
  {F H : I → ℝ} {T P Q : Finset G}

def old (v : I → G → ℝ) (B : I → Finset G) (i : I) := value v i (B i)

theorem chains_of_sale [Fintype G] [DecidableEq G]
    {C : Finset G} {h c d : G}
    (s : Deck v C h ρ B c d) (gen : ∀ i, Function.Injective (value v i))
    (outside : ρ ∉ D) (stock : ∀ i ∈ D, i ∉ K → A i = B i)
    (fix : Within D σ) (pay : ∀ i ∈ D, old v B i ≤ value v i (A (σ i))) :
    Chains (Edge v ρ B) D K σ := by
  refine ⟨fix,?_⟩
  intro i id inactive
  have sn : σ i ≠ ρ := fun e => outside (e ▸ fix.mem id)
  have ni : i ≠ ρ := fun e => outside (e ▸ id)
  have le := pay _ id
  rw [stock _ (fix.mem id) inactive] at le
  rcases le.eq_or_lt with eq|lt
  · left
    have physical := gen i eq
    have nonempty : (B i).Nonempty := by
      rcases s.form i ni with ⟨q,_,eq⟩|pair
      · simp [eq]
      · exact card_pos.mp (by rw [pair.1]; decide)
    obtain ⟨x,xi⟩ := nonempty
    exact s.distinct (physical ▸ xi) xi
  · exact Or.inr ⟨ni,sn,lt⟩

theorem keep_old (e : j = i ∨ Edge v ρ B i j) :
    old v B i ≤ value v i (B j) := by
  rcases e with rfl|e
  · exact le_rfl
  · exact e.2.2.le

/-- One purchase via an actual path contained in the selected seats. -/
theorem route_sale (clr : Clear (Edge v ρ B)) (it : Walk (Edge v ρ B) i t)
    (sub : ∀ j, Walk (Edge v ρ B) i j → Walk (Edge v ρ B) j t → j ∈ D)
    (pay : old v B t ≤ value v t (A i)) (other : ∀ j ∈ D, j ≠ i → A j = B j) :
    Sold v D (old v B) A := by
  obtain ⟨σ,path⟩ := route clr it
  have fix : Within D σ := by
    intro j jd
    by_contra moved
    exact jd (sub _ (path.along j moved).1 (path.along j moved).2)
  refine ⟨σ,fix,?_⟩
  intro j jd
  by_cases jt : j = t
  · subst j; rwa [path.endslot]
  have ne : σ j ≠ i := fun e => jt (σ.injective (e.trans path.endslot.symm))
  rw [other _ (fix.mem jd) ne]
  exact keep_old (path.loose j jt)

/-- Two disjoint actual paths, with no assigned slot outside the
chosen seats. This includes either or both trivial paths. -/
theorem two_routes (clr : Clear (Edge v ρ B))
    (it : Walk (Edge v ρ B) i t) (jw : Walk (Edge v ρ B) j w)
    (sep : Separated (Edge v ρ B) i t j w)
    (si : ∀ r, Walk (Edge v ρ B) i r → Walk (Edge v ρ B) r t → r ∈ D)
    (sj : ∀ r, Walk (Edge v ρ B) j r → Walk (Edge v ρ B) r w → r ∈ D)
    (pay : old v B t ≤ value v t (A i)) (pay' : old v B w ≤ value v w (A j))
    (other : ∀ r ∈ D, r ≠ i → r ≠ j → A r = B r) :
    Sold v D (old v B) A := by
  obtain ⟨σ,p⟩ := route clr it
  obtain ⟨τ,q⟩ := route clr jw
  have fixed (a t : I) (π : Equiv.Perm I) (path : Route (Edge v ρ B) a t π)
      (sub : ∀ r, Walk (Edge v ρ B) a r → Walk (Edge v ρ B) r t → r ∈ D) :
      Within D π := by
    intro r rd
    by_contra moved
    exact rd (sub _ (path.along r moved).1 (path.along r moved).2)
  have fix := (fixed i t σ p si).trans (fixed j w τ q sj)
  have pt : τ (σ t) = i := by rw [p.endslot,sep.miss .refl it q]
  have qw : τ (σ w) = j := by rw [sep.flip.miss jw .refl p,q.endslot]
  refine ⟨σ.trans τ,fix,?_⟩
  intro r rd
  rw [Equiv.trans_apply]
  by_cases rt : r = t
  · subst r; rwa [pt]
  by_cases rw' : r = w
  · subst r; rwa [qw]
  have ri : τ (σ r) ≠ i := fun e => rt (σ.injective (τ.injective (e.trans pt.symm)))
  have rj : τ (σ r) ≠ j := fun e => rw' (σ.injective (τ.injective (e.trans qw.symm)))
  rw [other (τ (σ r)) (fix.mem rd) ri rj]
  by_cases sr : σ r = r
  · rw [sr]
    exact keep_old (q.loose r rw')
  · rw [sep.follow p q sr]
    exact keep_old (p.loose r rt)

end
#print axioms Chains.origin
#print axioms Chains.suffix
#print axioms chains_of_sale
#print axioms two_routes
end EFXNPlusFive.Exchange
