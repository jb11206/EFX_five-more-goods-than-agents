import EFXNPlusFive.CommonJoint

/-!
# Simultaneous old paths with recut physical slots

The replacement packets may draw from either of the two released
packets and the free labels. They need not come from separate pads.
-/
namespace EFXNPlusFive.CommonJoint
open Finset Early CommonTopRepair
open EFXNPlusFive.Quartet (Walk)

variable {I G : Type*} [Fintype I] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P : Finset I} {B : I → Finset G}
  {rank : I → ℕ} {r t i j : I} {S T : Finset G} {a b c d : G}

/-- A true two-slot comparison; away from the two terminals every
nonstationary recipient moves along an old strict arc. -/
theorem Selected.no_dual (s : Selected v C rank P B)
    (hr : r ∈ P) (ht : t ∈ P) (rt : r ≠ t)
    (rs : S ⊆ C) (tt : T ⊆ C) (sc : 2 ≤ S.card) (tc : 2 ≤ T.card)
    (dis : Disjoint S T)
    (locality : ∀ x ∈ S ∪ T, x ∈ B r ∨ x ∈ B t ∨ ∀ l, x ∉ B l)
    (sg : Guarded v B S) (tg : Guarded v B T)
    (ri : Walk (Arc v B) r i) (tj : Walk (Arc v B) t j)
    (sep : ¬ Walk (Arc v B) t i)
    (bid : value v i (B i) < value v i S)
    (take : value v j (B j) ≤ value v j T) : False := by
  obtain ⟨σ,hri,htj,hpath⟩ := Quartet.join_routes s.clear ri tj sep
  let Q := swapIn (swapIn B r S) t T
  have qr : Q r = S := by simp [Q,swapIn,rt]
  have qt : Q t = T := swapIn_self _ _ _
  have qo (l : I) (lr : l ≠ r) (lt : l ≠ t) : Q l = B l := by
    simp [Q,swapIn,lr,lt]
  have apart (x : G) (hx : x ∈ S ∪ T) (l : I) (lr : l ≠ r) (lt : l ≠ t) :
      x ∉ B l := by
    intro h
    rcases locality x hx with er|et|none
    · exact lr (s.paid.unique l r x h er)
    · exact lt (s.paid.unique l t x h et)
    exact none l h
  -- Neither single replacement need be valid in isolation.
  have distinctSlots (l k : I) (x : G) (hl : x ∈ Q l) (hk : x ∈ Q k) : l = k := by
    by_cases lr : l = r
    · rw [lr,qr] at hl
      by_cases kr : k = r
      · exact lr.trans kr.symm
      by_cases kt : k = t
      · rw [kt,qt] at hk
        exact (disjoint_left.mp dis hl hk).elim
      rw [qo k kr kt] at hk
      exact (apart x (mem_union_left _ hl) k kr kt hk).elim
    by_cases lt : l = t
    · rw [lt,qt] at hl
      by_cases kt : k = t
      · exact lt.trans kt.symm
      by_cases kr : k = r
      · rw [kr,qr] at hk
        exact (disjoint_left.mp dis hk hl).elim
      rw [qo k kr kt] at hk
      exact (apart x (mem_union_right _ hl) k kr kt hk).elim
    rw [qo l lr lt] at hl
    by_cases kr : k = r
    · rw [kr,qr] at hk
      exact (apart x (mem_union_left _ hk) l lr lt hl).elim
    by_cases kt : k = t
    · rw [kt,qt] at hk
      exact (apart x (mem_union_right _ hk) l lr lt hl).elim
    rw [qo k kr kt] at hk
    exact s.paid.unique l k x hl hk
  have kq : Deck C P Q := by
    refine ⟨s.paid.three,?_,?_,?_,distinctSlots⟩
    · intro l hl
      by_cases lr : l = r
      · rw [lr,qr]; exact ⟨sc,rs⟩
      by_cases lt : l = t
      · rw [lt,qt]; exact ⟨tc,tt⟩
      rw [qo l lr lt]; exact s.paid.active _ hl
    · intro l hl
      rw [qo l (fun eq => hl (eq.symm ▸ hr)) (fun eq => hl (eq.symm ▸ ht))]
      exact s.paid.bare _ hl
    intro x xc
    obtain ⟨l,hl⟩ := s.paid.outside x xc
    have np : l ∉ P := fun h => xc ((s.paid.active l h).2 hl)
    exact ⟨l,by rwa [qo l (fun eq => np (eq.symm ▸ hr)) (fun eq => np (eq.symm ▸ ht))]⟩
  have guard (l : I) : Guarded v B (Q l) := by
    by_cases lr : l = r
    · rwa [lr,qr]
    by_cases lt : l = t
    · rwa [lt,qt]
    rw [qo l lr lt]
    exact fun a => s.paid.efx a l
  have gain (l : I) : value v l (B l) ≤ value v l (Q (σ l)) := by
    by_cases li : l = i
    · rw [li,hri,qr]; exact bid.le
    by_cases lj : l = j
    · rw [lj,htj,qt]; exact take
    rw [qo _ (fun e => li (σ.injective (e.trans hri.symm)))
      (fun e => lj (σ.injective (e.trans htj.symm)))]
    rcases hpath l li lj with eq|edge
    · rw [eq]
    exact le_of_lt edge
  exact s.forbid (s.comparison Q kq guard σ gain) gain ⟨i,by rwa [hri,qr]⟩

/-- The crossed arms and one actual pad give a particularly common
instance: a,b came from r; c from t; d is either in t or free. -/
theorem Selected.no_crossed_arms (s : Selected v C rank P B)
    (hr : r ∈ P) (ht : t ∈ P) (rt : r ≠ t)
    (ha : a ∈ B r) (hb : b ∈ B r) (ab : a ≠ b) (hc : c ∈ B t)
    (hd : d ∈ C) (whereD : d ∈ B t ∨ ∀ l, d ∉ B l) (cd : c ≠ d)
    (ri : Walk (Arc v B) r i) (tj : Walk (Arc v B) t j)
    (sep : ¬ Walk (Arc v B) t i)
    (bid : value v i (B i) < value v i {a,c})
    (take : value v j (B j) ≤ value v j {b,d}) : False := by
  have off (x : G) (hx : x ∈ B r) : x ≠ c ∧ x ≠ d := by
    constructor
    · exact fun eq => rt (s.paid.unique r t c (eq ▸ hx) hc)
    intro eq
    exact whereD.elim (fun dt => rt (s.paid.unique r t d (eq ▸ hx) dt))
      (fun df => df r (eq ▸ hx))
  obtain ⟨ac,ad⟩ := off a ha
  obtain ⟨bc,bd⟩ := off b hb
  have sc := insert_subset ((s.paid.active r hr).2 ha)
    (singleton_subset_iff.mpr ((s.paid.active t ht).2 hc))
  have tc := insert_subset ((s.paid.active r hr).2 hb) (singleton_subset_iff.mpr hd)
  apply s.no_dual hr ht rt sc tc (card_pair ac).ge (card_pair bd).ge _ _
    (pair_guard sc (card_pair ac) s.paid.paid) (pair_guard tc (card_pair bd) s.paid.paid)
    ri tj sep bid take
  · apply disjoint_left.mpr
    intro x hx
    rcases mem_insert.mp hx with xa|xc
    · rw [xa]; simp [ab,ad]
    rw [mem_singleton.mp xc]; simp [bc.symm,cd]
  intro x hx
  simp only [mem_union,mem_insert,mem_singleton] at hx
  rcases hx with (rfl|rfl)|(rfl|rfl)
  · exact .inl ha
  · exact .inr (.inl hc)
  · exact .inl hb
  exact .inr whereD

#print axioms Selected.no_crossed_arms
end EFXNPlusFive.CommonJoint
