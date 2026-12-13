import EFXNPlusFive.CommonRivalCount
import EFXNPlusFive.CommonThreeRack

/-! Exact acceptance thresholds on remounted packets. The search may
restore old prices, but only when the two current deletion bills survive. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W V : I → Finset G} {C P T M J K U D N : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d l : I} {σ τ ρ : Equiv.Perm I}


namespace Wake
variable {S : Finset I} {L : I → ℝ} {Y : I → Prop}

def test (v : I → G → ℝ) (L : I → ℝ) (D : Finset G)
    (W : I → Finset G) (p i j : I) :=
  Pays v L D i (value v i (W j)) ∧ Heads v i (W p) (value v i (W j))

structure Arena (v : I → G → ℝ) (L : I → ℝ) (D : Finset G)
    (W : I → Finset G) (p : I) : Prop where
  full : ∀ g, ∃ i, g ∈ W i
  uniq : ∀ i j x, x ∈ W i → x ∈ W j → i = j
  cost : ∀ i j, j ≠ p → ∀ w, Pays v L D i w → Heads v i (W j) w
  live : ∀ i, i ≠ p → test v L D W p i i

theorem search (arena : Arena v L D W p) (yp : Y p)
    (no : ¬ ∃ a : OwnerMap I G, IsEFX v a) :
    ∃ S, Reach (test v L D W p) Y p S := by
  apply CommonReach.create _ Y _ yp arena.live
  intro π sold
  apply no
  apply exists_efx_of_bundles v (W ∘ π)
  · intro x
    obtain ⟨i,hi⟩ := arena.full x
    exact ⟨π.symm i,by simpa using hi⟩
  · exact fun i j x hi hj => π.injective (arena.uniq _ _ x hi hj)
  intro i j
  change Heads v i (W (π j)) (value v i (W (π i)))
  by_cases jp : π j = p
  · rw [jp];exact (sold i).2
  exact arena.cost i (π j) jp _ (sold i).1

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem lift (reach : Reach (test v L D W p) Y p S)
    (nn : ∀ i g, 0 ≤ v i g) (yi : Y i) (hj : j ∈ S)
    (charge : Pays v L D i (value v i (W j))) : i ∈ S ∧ i ≠ p := by
  rcases le_total (value v i (W p)) (value v i (W j)) with le|le
  · exact reach.closed j hj i yi
      ⟨charge,fun x hx => (self_heads nn i _ x hx).trans le⟩
  exact reach.closed p reach.start i yi ⟨charge.mono le,self_heads nn _ _⟩

omit [Fintype G] [DecidableEq I] in
theorem close_old (reach : Reach (test v L D W p) Y p S)
    (nn : ∀ i g, 0 ≤ v i g) (cost : ∀ i, Y i → Pays v L D i (value v i (O i)))
    (zone : ∀ j ∈ S, ∀ x ∈ W j, x ∉ C → ∀ i, x ∈ O i → Y i)
    (past : ∀ i j, Y j → i = j ∨ Arc v O i j → Y i) :
    ∀ i ∈ owners C O W S, ∀ j, j = i ∨ Arc v O j i → j ∈ S ∧ j ≠ p := by
  intro i hi j le
  obtain ⟨k,hk,x,hx,xc,eq⟩ := mem_owners.mp hi
  have yi := zone k hk x hx xc i (by rw [eq];simp)
  have yj := past j i yi le
  have gain : value v j (O j) ≤ value v j (O i) := le.elim (fun e => by rw [e]) le_of_lt
  exact lift reach nn yj hk ((cost j yj).mono (gain.trans
    (mono_value nn j (by rw [eq];exact singleton_subset_iff.mpr hx))))

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem never (reach : Reach (test v L D W p) Y p S)
    (nn : ∀ i g, 0 ≤ v i g) (hj : j ∈ S) (ej : W j = D)
    (budget : L p ≤ max (value v p (W p)) (value v p D)) : False := by
  have yp := reach.region _ reach.start
  rcases le_total (value v p (W p)) (value v p D) with le|le
  · rw [max_eq_right le] at budget
    exact (lift reach nn yp hj (by rw [ej];exact ⟨budget,self_heads nn _ _⟩)).2 rfl
  rw [max_eq_left le] at budget
  exact (lift reach nn yp reach.start
      ⟨budget,fun z hz => (self_heads nn p _ z hz).trans le⟩).2 rfl

/-- The X terminal from [1213] §2. A solitary new packet cannot get
stuck strictly inside the old p-cone with no bare predecessor. -/
theorem exterior (s : Trial v C rank {p,t,m} O)
    (arena : Arena v L D W p) (out : ¬ Home v O t p)
    (basic : ∀ j, ¬ Home v O t j → Pays v L D j (value v j (O j)))
    (pack : ∀ j, ¬ Home v O t j → j ≠ p →
      W j = D ∨ ∃ i x, ¬ Home v O t i ∧ x ∉ C ∧ O i = {x} ∧ W j = {x})
    (core : W p ⊆ C)
    (start : ∃ i, InX v O p t i ∧ value v i (O i) ≤ value v i (W p))
    (budget : L p ≤ max (value v p (W p)) (value v p D)) : False := by
  let Y : I → Prop := fun i => ¬ Home v O t i
  obtain ⟨S,R⟩ := search (Y:=Y) arena out s.no
  have bare (j : I) (hj : j ∈ S) (jp : j ≠ p) :
      ∃ i x, Y i ∧ x ∉ C ∧ O i = {x} ∧ W j = {x} :=
    (pack j (R.region j hj) jp).resolve_left (fun e => never R s.nn hj e budget)
  have zone : ∀ j ∈ S, ∀ x ∈ W j, x ∉ C → ∀ i, x ∈ O i → Y i := by
    intro j hj x hx xc i hi
    have jp : j ≠ p := fun e => xc (core (e ▸ hx))
    obtain ⟨l,z,yl,_,ol,wj⟩ := bare _ hj jp
    have il := s.paid.unique i l x hi (by rw [ol,← wj];exact hx)
    exact il.symm ▸ yl
  have past (i j : I) (yj : Y j) (le : i=j ∨ Arc v O i j) : Y i := by
    rcases le with rfl|edge
    · exact yj
    exact fun ti => yj (ti.tail edge)
  obtain ⟨i,xi,price⟩ := start
  obtain ⟨hi,ip⟩ := lift R s.nn xi.2 R.start ((basic i xi.2).mono price)
  obtain ⟨l,x,_,xc,ol,wi⟩ := bare _ hi ip
  have some : owners C O W S ≠ ∅ := nonempty_iff_ne_empty.mp
    ⟨l,mem_owners.mpr ⟨i,hi,x,by rw [wi];simp,xc,ol⟩⟩
  have size := (split s R.start (fun i _ j _ => arena.uniq i j) some
    (close_old R s.nn basic zone past)).1
  have small : (S.filter fun j => W j ⊆ C).card ≤ 1 := by
    apply card_le_one.mpr
    have only (j) (hj : j ∈ S.filter fun j => W j ⊆ C) : j = p := by
      by_contra jp
      obtain ⟨l,x,_,xc,_,eq⟩ := bare j (mem_filter.mp hj).1 jp
      exact xc ((mem_filter.mp hj).2 (by rw [eq];simp))
    exact fun i hi j hj => (only i hi).trans (only j hj).symm
  omega

end Wake
#print axioms Wake.exterior
end
end EFXNPlusFive.CommonTopMenu

