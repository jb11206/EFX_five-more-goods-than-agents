import EFXNPlusFive.CommonTopDispatch

/-!
# The three-packet menu [892] §2 and [908] §1

A receipt gets its actual packet, never an unpriced placeholder. The
permutation of the other slots is obtained from the original strict graph.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G}
variable {p t m k : I} {σ : Equiv.Perm I}

structure Parts (C P T H : Finset G) : Prop where
  cover : ∀ x, x ∈ C ↔ x ∈ P ∨ x ∈ T ∨ x ∈ H
  pt : ∀ x ∈ P, x ∉ T
  ph : ∀ x ∈ P, x ∉ H
  th : ∀ x ∈ T, x ∉ H

omit [DecidableEq G] in
theorem Parts.swap (S : Parts C P T H) : Parts C T P H := by
  refine ⟨?_,fun x ht hp => S.pt x hp ht,S.th,S.ph⟩
  intro x; rw [S.cover, or_left_comm]

omit [DecidableEq G] in
theorem Parts.reverse (S : Parts C P T H) : Parts C H T P := by
  refine ⟨?_,fun x hh ht => S.th x ht hh,fun x hh hp => S.ph x hp hh,
    fun x ht hp => S.pt x hp ht⟩
  intro x; rw [S.cover,← or_assoc,or_comm (a := x ∈ P ∨ x ∈ T),
    or_comm (a := x ∈ P) (b := x ∈ T)]

omit [DecidableEq G] in
theorem Parts.shift (S : Parts C P T H) : Parts C H P T := S.swap.reverse

/-- Three distinguished slots before applying a path permutation. -/
def board (O : I → Finset G) (p t m : I) (P T H : Finset G) (i : I) : Finset G :=
  if i = p then P else if i = t then T else if i = m then H else O i

omit [DecidableEq G] in
theorem distinct (U : PaidThree v C {p,t,m} O) : p ≠ t ∧ p ≠ m ∧ t ≠ m := by
  have size := U.three
  have tm : t ≠ m := by
    intro e
    rw [e,insert_eq_of_mem (mem_singleton_self m)] at size
    by_cases eq : p = m
    · rw [eq,insert_eq_of_mem (mem_singleton_self m),card_singleton] at size; contradiction
    · rw [card_pair eq] at size; contradiction
  have pm : p ≠ m := by
    intro e
    rw [e,insert_eq_of_mem (show m ∈ ({t,m} : Finset I) by simp),card_pair tm] at size
    contradiction
  have pt : p ≠ t := by
    intro e
    rw [e,insert_eq_of_mem (show t ∈ ({t,m} : Finset I) by simp),card_pair tm] at size
    contradiction
  exact ⟨pt,pm,tm⟩

theorem board_real (U : PaidThree v C {p,t,m} O) (S : Parts C P T H) :
    let Z := board O p t m P T H
    (∀ x, ∃ i, x ∈ Z i) ∧ (∀ i j x, x ∈ Z i → x ∈ Z j → i = j) := by
  let Z := board O p t m P T H
  obtain ⟨pt,pm,tm⟩ := distinct U
  have zp : Z p = P := by simp [Z,board]
  have zt : Z t = T := by simp [Z,board,pt.symm]
  have zm : Z m = H := by simp [Z,board,pm.symm,tm.symm]
  have same (i) (hi : i ∉ ({p,t,m} : Finset I)) : Z i = O i := by
    simp only [mem_insert,mem_singleton,not_or] at hi
    simp [Z,board,hi.1,hi.2.1,hi.2.2]
  have old (x) (out : x ∉ C) (i) (hx : x ∈ Z i) : x ∈ O i := by
    by_cases hi : i ∈ ({p,t,m} : Finset I)
    · simp only [mem_insert,mem_singleton] at hi
      rcases hi with e|e|e
      · rw [e,zp] at hx; exact (out ((S.cover x).mpr (Or.inl hx))).elim
      · rw [e,zt] at hx; exact (out ((S.cover x).mpr (Or.inr (Or.inl hx)))).elim
      · rw [e,zm] at hx; exact (out ((S.cover x).mpr (Or.inr (Or.inr hx)))).elim
    rwa [same i hi] at hx
  let slot (x : G) := if x ∈ P then p else if x ∈ T then t else m
  have tag (x) (xc : x ∈ C) (i) (hx : x ∈ Z i) : i = slot x := by
    by_cases hi : i ∈ ({p,t,m} : Finset I)
    · simp only [mem_insert,mem_singleton] at hi
      rcases hi with e|e|e
      · rw [e,zp] at hx; simp [slot,hx,e]
      · rw [e,zt] at hx
        have np : x ∉ P := fun hp => S.pt _ hp hx
        simp [slot,np,hx,e]
      · rw [e,zm] at hx
        have np : x ∉ P := fun hp => S.ph _ hp hx
        have nt : x ∉ T := fun ht => S.th _ ht hx
        simp [slot,np,nt,e]
    obtain ⟨q,qc,hq⟩ := U.bare i hi
    rw [same i hi,hq] at hx
    exact (qc ((mem_singleton.mp hx) ▸ xc)).elim
  change (∀ x, ∃ i, x ∈ Z i) ∧ (∀ i j x, x ∈ Z i → x ∈ Z j → i = j)
  constructor
  · intro x
    by_cases xc : x ∈ C
    · rcases (S.cover x).mp xc with hp|ht|hm
      · exact ⟨p,by rwa [zp]⟩
      · exact ⟨t,by rwa [zt]⟩
      · exact ⟨m,by rwa [zm]⟩
    obtain ⟨i,hx⟩ := U.outside x xc
    have hi : i ∉ ({p,t,m} : Finset I) := fun hi => xc ((U.active i hi).2 hx)
    exact ⟨i,by rwa [same i hi]⟩
  · intro i j x hi hj
    by_cases xc : x ∈ C
    · exact (tag x xc i hi).trans (tag x xc j hj).symm
    exact U.unique i j x (old _ xc i hi) (old _ xc j hj)

def Buys (v : I → G → ℝ) (P T H : Finset G) (i : I) (w : ℝ) : Prop :=
  Heads v i P w ∧ Heads v i T w ∧ Heads v i H w

omit [DecidableEq I] in
theorem Buys.mono {i : I} {w w' : ℝ} (A : Buys v P T H i w) (h : w ≤ w') :
    Buys v P T H i w' :=
  ⟨fun x hx => (A.1 x hx).trans h,fun x hx => (A.2.1 x hx).trans h,
    fun x hx => (A.2.2 x hx).trans h⟩

omit [DecidableEq I] in
theorem Buys.swap {i : I} {w : ℝ} (A : Buys v P T H i w) : Buys v T P H i w :=
  ⟨A.2.1,A.1,A.2.2⟩

omit [DecidableEq I] in
theorem Buys.reverse {i : I} {w : ℝ} (A : Buys v P T H i w) : Buys v H T P i w :=
  ⟨A.2.2,A.2.1,A.1⟩

omit [DecidableEq I] in
theorem self_heads (nn : ∀ i g, 0 ≤ v i g) (i : I) (Y : Finset G) :
    Heads v i Y (value v i Y) := fun x _ => mono_value nn i (erase_subset x Y)

theorem board_finish [Fintype G] (nn : ∀ i g, 0 ≤ v i g)
    (U : PaidThree v C {p,t,m} O) (S : Parts C P T H) (σ : Equiv.Perm I)
    (fund : ∀ i, Buys v P T H i (value v i (board O p t m P T H (σ i)))) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  obtain ⟨supply,uniq⟩ := board_real U S
  apply exists_efx_of_bundles v (fun i => board O p t m P T H (σ i))
  · intro x
    obtain ⟨i,hx⟩ := supply x
    exact ⟨σ.symm i,by rwa [σ.apply_symm_apply]⟩
  · exact fun i j x hi hj => σ.injective (uniq _ _ x hi hj)
  · intro i j
    have pay := fund i
    by_cases jp : σ j = p
    · simp only [board,ite_eq_left jp]; exact pay.1
    by_cases jt : σ j = t
    · simp only [board,ite_eq_right jp,ite_eq_left jt]; exact pay.2.1
    by_cases jm : σ j = m
    · simp only [board,ite_eq_right jp,ite_eq_right jt,ite_eq_left jm]; exact pay.2.2
    obtain ⟨x,_,hx⟩ := U.bare (σ j) (by simp [jp,jt,jm])
    simp only [board,ite_eq_right jp,ite_eq_right jt,ite_eq_right jm,hx]
    exact bare_heads (sum_nonneg (fun g _ => nn i g))

/-- One original p path awards P; t and m never move. The two fixed
centres pay at their new receipts, which may be below their old ones.
This version also serves the V+g return in [908] §3. -/
theorem one_path [Fintype G] (nn : ∀ i g, 0 ≤ v i g)
    (U : PaidThree v C {p,t,m} O) (S : Parts C P T H)
    (old : ∀ i, Buys v P T H i (value v i (O i)))
    (route : Route (Arrow v O) p k σ) (ft : σ t = t) (fm : σ m = m)
    (bid : value v k (O k) ≤ value v k P)
    (payt : Buys v P T H t (value v t T)) (paym : Buys v P T H m (value v m H)) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  obtain ⟨pt,pm,tm⟩ := distinct U
  apply board_finish nn U S σ
  intro i
  by_cases it : i = t
  · subst i
    simpa [board,ft,pt.symm] using payt
  by_cases im : i = m
  · subst i
    simpa [board,fm,pm.symm,tm.symm] using paym
  apply (old i).mono
  by_cases ik : i = k
  · subst i
    simpa [board,route.endslot] using bid
  have np : σ i ≠ p := fun e => ik (σ.injective (e.trans route.endslot.symm))
  have nt : σ i ≠ t := fun e => it (σ.injective (e.trans ft.symm))
  have nm : σ i ≠ m := fun e => im (σ.injective (e.trans fm.symm))
  simp only [board,ite_eq_right np,ite_eq_right nt,ite_eq_right nm]
  rcases route.loose i ik with fix|edge
  · rw [fix]
  · exact le_of_lt edge

omit [DecidableEq G] in
/-- The other branch uses the same core with p,t interchanged. -/
theorem swapped (U : PaidThree v C {p,t,m} O) : PaidThree v C {t,p,m} O := by
  have eq : ({t,p,m} : Finset I) = {p,t,m} := by
    ext i; simp only [mem_insert,or_left_comm]
  rwa [eq]

def Wants (v : I → G → ℝ) (O : I → Finset G) (p : I) (H : Finset G) : Prop :=
  ∃ k, Walk (Arrow v O) p k ∧ value v k (O k) < value v k H

def Shut (v : I → G → ℝ) (O : I → Finset G) (p : I) (H : Finset G) : Prop :=
  ∀ k, Walk (Arrow v O) p k → value v k H ≤ value v k (O k)

omit [DecidableEq I] [DecidableEq G] in
theorem choose_route [Fintype I] (clr : Clear (Arrow v O)) (pt : p ≠ t)
    (src : ∀ i, value v i (O t) ≤ value v i (O i))
    (blocked : Shut v O m H) (want : Wants v O p H) :
    ∃ k σ, Route (Arrow v O) p k σ ∧ σ t = t ∧ σ m = m ∧
      value v k (O k) < value v k H := by
  obtain ⟨k,path,bid⟩ := want
  obtain ⟨σ,hσ⟩ := route clr path
  refine ⟨k,σ,hσ,?_,?_,bid⟩
  · by_contra ne
    have ht := (hσ.along _ ne).1
    cases ht with
    | refl => exact pt rfl
    | tail _ edge => exact (not_lt_of_ge (src _)) edge
  · by_contra ne
    exact (not_lt_of_ge (blocked _ (hσ.along _ ne).2)) bid

/-- A zero-length p path suffices if m can pay all heads from H. -/
theorem straight [Fintype G] (nn : ∀ i g, 0 ≤ v i g)
    (U : PaidThree v C {p,t,m} O) (S : Parts C P T H)
    (old : ∀ i, Buys v P T H i (value v i (O i)))
    (pp : O p ⊆ P) (tt : O t ⊆ T)
    (pay : Buys v P T H m (value v m H)) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  have rt : Route (Arrow v O) p p (Equiv.refl I) :=
    ⟨rfl,fun _ _ => Or.inl rfl,fun _ bad => (bad rfl).elim⟩
  exact one_path nn U S old rt rfl rfl (mono_value nn p pp)
    ((old t).mono (mono_value nn t tt)) pay

/-- If the m row buys the menu using P, a p path to H completes. -/
theorem p_to_H [Fintype I] [Fintype G] (nn : ∀ i g, 0 ≤ v i g)
    (U : PaidThree v C {p,t,m} O) (S : Parts C P T H)
    (old : ∀ i, Buys v P T H i (value v i (O i)))
    (tt : O t ⊆ T)
    (clr : Clear (Arrow v O)) (tsrc : ∀ i, value v i (O t) ≤ value v i (O i))
    (blocked : Shut v O m H) (want : Wants v O p H)
    (pay : Buys v P T H m (value v m P)) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  obtain ⟨k,σ,path,ft,fm,bid⟩ := choose_route clr (distinct U).1 tsrc blocked want
  exact one_path nn U S.reverse (fun i => (old i).reverse) path ft fm bid.le
    (((old t).mono (mono_value nn t tt)).reverse) pay.reverse

omit [DecidableEq I] in
theorem heads_of_ge (nn : ∀ i g, 0 ≤ v i g) {i : I} {Y : Finset G} {w : ℝ}
    (high : value v i Y ≤ w) : Heads v i Y w :=
  fun x hx => (self_heads nn i Y x hx).trans high

/-- The sharp [908] §1 comparison and source exclusion. The same *physical*
P head beats both other offers. No positivity, strict prices, or acyclicity
of any changed allocation are used. -/
theorem menu [Fintype I] [Fintype G] (nn : ∀ i g, 0 ≤ v i g)
    (U : PaidThree v C {p,t,m} O) (S : Parts C P T H)
    (old : ∀ i, Buys v P T H i (value v i (O i)))
    (pp : O p ⊆ P) (tt : O t ⊆ T)
    (clr : Clear (Arrow v O)) (psrc : ∀ i, value v i (O p) ≤ value v i (O i))
    (tsrc : ∀ i, value v i (O t) ≤ value v i (O i))
    (blocked : Shut v O m H) (want : Wants v O t H) :
    (∃ f : OwnerMap I G, IsEFX v f) ∨
      (Shut v O p H ∧ ∃ x ∈ P,
        max (value v m T) (value v m H) < value v m (P.erase x)) := by
  by_cases yes : ∃ f : OwnerMap I G, IsEFX v f
  · exact Or.inl yes
  right
  have witness : ∃ x ∈ P, max (value v m T) (value v m H) < value v m (P.erase x) := by
    by_contra miss
    have buy : Heads v m P (max (value v m T) (value v m H)) :=
      fun x hx => le_of_not_gt (fun h' => miss ⟨x,hx,h'⟩)
    rcases le_total (value v m T) (value v m H) with th|ht
    · rw [max_eq_right th] at buy
      exact yes (straight nn U S old pp tt ⟨buy,heads_of_ge nn th,self_heads nn m H⟩)
    · rw [max_eq_left ht] at buy
      exact yes (p_to_H nn (swapped U) S.swap (fun i => (old i).swap) pp clr psrc
        blocked want ⟨self_heads nn m T,buy,heads_of_ge nn ht⟩)
  refine ⟨?_,witness⟩
  intro k path
  apply le_of_not_gt
  intro bid
  obtain ⟨x,hx,big⟩ := witness
  have expensive := big.le.trans (mono_value nn m (erase_subset x P))
  exact yes (p_to_H nn U S old tt clr tsrc blocked ⟨k,path,bid⟩
    ⟨self_heads nn m P,heads_of_ge nn ((le_max_left _ _).trans expensive),
      heads_of_ge nn ((le_max_right _ _).trans expensive)⟩)

/-- Both paths force a completion. This is the [892] §2 menu. -/
theorem two_paths [Fintype I] [Fintype G] (nn : ∀ i g, 0 ≤ v i g)
    (U : PaidThree v C {p,t,m} O) (S : Parts C P T H)
    (old : ∀ i, Buys v P T H i (value v i (O i)))
    (pp : O p ⊆ P) (tt : O t ⊆ T)
    (clr : Clear (Arrow v O)) (psrc : ∀ i, value v i (O p) ≤ value v i (O i))
    (tsrc : ∀ i, value v i (O t) ≤ value v i (O i))
    (blocked : Shut v O m H) (want : Wants v O t H) (more : Wants v O p H) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  rcases menu nn U S old pp tt clr psrc tsrc blocked want with done | ⟨shut,_⟩
  · exact done
  obtain ⟨k,path,bid⟩ := more
  exact (not_lt_of_ge (shut _ path) bid).elim

#print axioms one_path
#print axioms menu
#print axioms two_paths

end
end EFXNPlusFive.CommonTopMenu

