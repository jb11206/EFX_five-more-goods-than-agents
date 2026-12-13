import EFXNPlusFive.FreeFreightStack

/-!
# Common-bill tests with an exterior packet and reserved inner pair

No price is imposed at the remaining vacancy. For the last mixed-head
step the high-pure bills may be asserted only on the occupied inner
singletons, with the actual price of the reserved pair given separately.
-/
namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [Fintype G] [DecidableEq I]
    {X : Finset I} {T S Q C D J K : Finset G} {p t r : I}
    {V H R A : I → Finset G} {v : I → G → ℝ}

omit [Fintype G] in
theorem rack_sharp (ht : t ∈ X) (hp : p ∈ X.erase t)
    (seats : Seats H ((X.erase t).erase p) T) (dis : Disjoint T Q)
    (pay : I → Finset G → Prop) (hq : pay p Q)
    (hf : ∀ i ∈ (X.erase t).erase p, ∀ g ∈ H i, pay i {g}) :
    ∃ V, Rack X T Q t p V ∧ ∀ i ∈ X.erase t, pay i (V i) := by
  obtain ⟨V,x,paid⟩ := rack_of_seats ht hp seats dis
    (fun i Y => i ∈ (X.erase t).erase p → pay i Y) (fun _ => hq)
    (fun i _ g hg hi => hf _ hi _ hg)
  refine ⟨V,x,?_⟩
  intro i hi
  by_cases h : i = p
  · rwa [h,x.pair]
  exact paid _ hi (mem_erase.mpr ⟨h,hi⟩)

theorem Freight.quartet (a : Freight X S J A)
    (u : Partition C S T) (h8 : C.card = 8)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hJ : J.card = 2 ∧ J ⊆ C) (hK : K.card = 4 ∧ K ⊆ C)
    (hQJ : Disjoint Q J) (hQK : Disjoint Q K) (hJK : Disjoint J K)
    (ht : t ∈ X) (hp : p ∈ X.erase t) (seats : Seats H ((X.erase t).erase p) T)
    (high : ∀ i ∈ (X.erase t).erase p, ∀ g ∈ H i, Covers v C K i {g})
    (payQ : Covers v C K p Q) (cur : ∀ i ∉ X, Covers v C K i (A i)) :
    ∃ E B, Inventory C t E B ∧ B t = K ∧ ∀ i, i ≠ t → Covers v C (B t) i (B i) := by
  obtain ⟨V,x,pay⟩ := rack_sharp ht hp seats
    (disjoint_left.mpr (fun _ ht' hq => u.right ht' (hQ.2 hq)))
    (Covers v C K) payQ high
  obtain ⟨r,_,st⟩ := x.stack a u hQ.2 hJ.2 hK.2 hQJ hQK hJK
    (by rw [hQ.1,hJ.1,hK.1,h8])
  refine ⟨_,_,st.quartet hQ.1 hJ.1 hK.1,st.unfilled,?_⟩
  rw [st.unfilled]
  exact x.pay _ pay cur

variable [Fintype I]

theorem Freight.dual (a : Freight X S D R) (b : Freight X S J A)
    (hv : ∀ i g, 0 ≤ v i g) (u : Partition C S T) (h8 : C.card = 8)
    (hD : D.card = 2 ∧ D ⊆ K)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hJ : J.card = 3 ∧ J ⊆ C) (hK : K.card = 3 ∧ K ⊆ C)
    (hQJ : Disjoint Q J) (hQK : Disjoint Q K) (hJK : Disjoint J K)
    (ht : t ∈ X) (hp : p ∈ X.erase t) (seats : Seats H ((X.erase t).erase p) T)
    (high : ∀ i ∈ (X.erase t).erase p, ∀ g ∈ H i, Dual v C K J i {g})
    (payQ : Dual v C K J p Q)
    (old : ∀ i ∉ X, Covers v C J i (R i)) (cur : ∀ i ∉ X, Dual v C K J i (A i)) :
    ∃ E B r, Double C t r E B ∧ r ∉ X ∧ A r = J ∧ B r = J ∧ B t = K ∧
      (∀ i, i ≠ t → Dual v C (B t) (B r) i (B i)) ∧ Switch v C t r B := by
  obtain ⟨V,x,pay⟩ := rack_sharp ht hp seats
    (disjoint_left.mpr (fun _ ht' hq => u.right ht' (hQ.2 hq)))
    (Dual v C K J) payQ high
  obtain ⟨r,hr,st⟩ := x.stack b u hQ.2 hJ.2 hK.2 hQJ hQK hJK
    (by rw [hQ.1,hJ.1,hK.1,h8])
  let B := combine X t V A K
  have br : B r = J := st.outer
  have bt : B t = K := st.unfilled
  have bar : A r = J := (combine_out ht hr).symm.trans br
  have slots (j) (hj : j ≠ r) :
      ((B j).card ≤ 3 ∧ B j ⊆ C) ∨ ∃ g ∉ C, B j = {g} := by
    by_cases he : j ∈ ({p,r,t} : Finset I)
    · refine Or.inl ⟨?_,st.inside _ he⟩
      simp only [mem_insert,mem_singleton] at he
      rcases he with h | h | h
      · rw [h,show B p = Q from st.inner,hQ.1]; decide
      · contradiction
      rw [h,bt,hK.1]
    exact Or.inr (st.bare _ he)
  refine ⟨_,B,r,st.double hQ.1 hJ.1 hK.1,hr,bar,br,bt,?_,?_⟩
  · rw [br,bt]
    exact x.pay _ pay cur
  apply x.switch (A := B) u a hv hQ ⟨hD.1,hD.2.trans hK.2⟩ (Disjoint.mono_right hD.2 hQK)
    (fun g _ => st.cover g) slots (by rw [br]; exact hJ.2)
    ⟨p,st.pr,st.inner.symm.subset⟩ ⟨t,st.rt.symm,hD.2.trans bt.symm.subset⟩
  · rw [br]
    exact fun i hi => ⟨(pay i hi).1,(pay i hi).2.2⟩
  rw [br]
  exact old

#print axioms Freight.quartet
#print axioms Freight.dual
end EFXNPlusFive.FreeHole
