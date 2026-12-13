import EFXNPlusFive.CommonTopBridge

/-! Disjoint active-slot changes on the same joint selector. The
unassigned core labels need not be the original spare. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint

noncomputable section
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z : G} {σ τ ρ : Equiv.Perm I}

/-- A possible 322 or 222 replacement on the same core. -/
structure Patch (C P T H : Finset G) : Prop where
  left : 2 ≤ P.card ∧ P ⊆ C
  middle : 2 ≤ T.card ∧ T ⊆ C
  right : 2 ≤ H.card ∧ H ⊆ C
  pt : ∀ x ∈ P, x ∉ T
  ph : ∀ x ∈ P, x ∉ H
  th : ∀ x ∈ T, x ∉ H

omit [DecidableEq G] [Fintype I] [Fintype G] in
theorem rotate_old (U : PaidThree v C {p,t,m} O) : PaidThree v C {m,p,t} O := by
  have eq : ({m,p,t} : Finset I) = {p,t,m} := by
    ext i; simp only [mem_insert,mem_singleton,or_left_comm,or_comm]
  rwa [eq]

omit [DecidableEq G] [Fintype I] [Fintype G] in
theorem Patch.deck_new (S : Patch C P T H) (U : PaidThree v C {p,t,m} O) :
    Deck C {p,t,m} (board O p t m P T H) := by
  classical
  let Z := board O p t m P T H
  obtain ⟨pt,pm,tm⟩ := distinct U
  have zp : Z p = P := by simp [Z,board]
  have zt : Z t = T := by simp [Z,board,pt.symm]
  have zm : Z m = H := by simp [Z,board,pm.symm,tm.symm]
  have same (i) (hi : i ∉ ({p,t,m} : Finset I)) : Z i = O i := by
    simp only [mem_insert,mem_singleton,not_or] at hi
    simp [Z,board,hi.1,hi.2.1,hi.2.2]
  have active (i) (hi : i ∈ ({p,t,m} : Finset I)) : 2 ≤ (Z i).card ∧ Z i ⊆ C := by
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with eq|eq|eq
    · rw [eq,zp];exact S.left
    · rw [eq,zt];exact S.middle
    · rw [eq,zm];exact S.right
  have out (g : G) (ng : g ∉ C) (i) (hi : g ∈ Z i) : g ∈ O i := by
    have h' : i ∉ ({p,t,m} : Finset I) := fun h' => ng ((active i h').2 hi)
    rwa [same i h'] at hi
  let slot (x : G) := if x ∈ P then p else if x ∈ T then t else m
  have tag (g) (gc : g ∈ C) (i) (hi : g ∈ Z i) : i = slot g := by
    by_cases h' : i ∈ ({p,t,m} : Finset I)
    · simp only [mem_insert,mem_singleton] at h'
      rcases h' with eq|eq|eq
      · rw [eq,zp] at hi; simp [slot,hi,eq]
      · rw [eq,zt] at hi
        have np : g ∉ P := fun hp => S.pt _ hp hi
        simp [slot,np,hi,eq]
      · rw [eq,zm] at hi
        have np : g ∉ P := fun hp => S.ph _ hp hi
        have nt : g ∉ T := fun ht => S.th _ ht hi
        simp [slot,np,nt,eq]
    obtain ⟨q,qc,hq⟩ := U.bare i h'
    rw [same i h',hq] at hi
    exact (qc ((mem_singleton.mp hi) ▸ gc)).elim
  change Deck C {p,t,m} Z
  refine ⟨U.three,active,?_,?_,?_⟩
  · intro i hi; rw [same i hi];exact U.bare i hi
  · intro g hg
    obtain ⟨i,hi⟩ := U.outside g hg
    have np : i ∉ ({p,t,m} : Finset I) := fun he => hg ((U.active i he).2 hi)
    exact ⟨i,by rwa [same i np]⟩
  · intro i l g hi hl
    by_cases gc : g ∈ C
    · exact (tag g gc i hi).trans (tag g gc l hl).symm
    exact U.unique i l g (out g gc i hi) (out g gc l hl)

omit [Fintype G] [Fintype I] in
theorem counter (sel : Selected v C rank {p,t,m} O) (S : Patch C P T H)
    (old : ∀ a, Buys v P T H a (value v a (O a)))
    (fk : σ k = p) (fj : σ j = t) (fi : σ i = m)
    (gain : ∀ a, a ≠ k → a ≠ j → a ≠ i → value v a (O a) ≤ value v a (O (σ a)))
    (buyP : value v k (O k) < value v k P)
    (buyT : value v j (O j) ≤ value v j T)
    (buyH : value v i (O i) ≤ value v i H) : False := by
  let Z := board O p t m P T H
  obtain ⟨pt,pm,tm⟩ := distinct sel.paid
  have zp : Z p = P := by simp [Z,board]
  have zt : Z t = T := by simp [Z,board,pt.symm]
  have zm : Z m = H := by simp [Z,board,pm.symm,tm.symm]
  have same (a) (np : a ≠ p) (nt : a ≠ t) (nm : a ≠ m) : Z a = O a := by
    simp [Z,board,np,nt,nm]
  have guard (a) : Early.Guarded v O (Z a) := by
    by_cases ap : a = p
    · rw [ap,zp];exact fun r => (old r).1
    by_cases at' : a = t
    · rw [at',zt];exact fun r => (old r).2.1
    by_cases am : a = m
    · rw [am,zm];exact fun r => (old r).2.2
    rw [same a ap at' am];exact fun r => sel.paid.efx r a
  have earns (a) : value v a (O a) ≤ value v a (Z (σ a)) := by
    by_cases ak : a = k
    · rw [ak,fk,zp];exact buyP.le
    by_cases aj : a = j
    · rw [aj,fj,zt];exact buyT
    by_cases ai : a = i
    · rw [ai,fi,zm];exact buyH
    rw [same (σ a) (fun e => ak (σ.injective (e.trans fk.symm)))
      (fun e => aj (σ.injective (e.trans fj.symm)))
      (fun e => ai (σ.injective (e.trans fi.symm)))]
    exact gain a ak aj ai
  exact sel.forbid (sel.comparison Z (S.deck_new sel.paid) guard σ earns)
    earns ⟨k,by rw [fk,zp]; exact buyP⟩

omit [Fintype G] in
theorem two_counter (sel : Selected v C rank {p,t,m} O) (S : Patch C P T H)
    (old : ∀ a, Buys v P T H a (value v a (O a)))
    (first : Route (Arrow v O) p k σ) (second : Route (Arrow v O) t j τ)
    (sep : ¬ Walk (Arrow v O) t k)
    (fm : σ m = m) (gm : τ m = m)
    (buyP : value v k (O k) < value v k P)
    (buyT : value v j (O j) ≤ value v j T)
    (buyH : value v m (O m) ≤ value v m H) : False := by
  obtain ⟨π,fk,fj,fi,gain⟩ := combine sel.clear first second sep fm gm
  exact counter sel S old fk fj fi (fun a ak aj _ => gain a ak aj) buyP buyT buyH

omit [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G] in
theorem apart (first : Route (Arrow v O) p k σ) (second : Route (Arrow v O) t j τ)
    (sep : ¬ Walk (Arrow v O) t k) :
    τ k = k ∧ σ t = t ∧ (∀ a, τ a ≠ a → σ (τ a) = τ a) := by
  refine ⟨?_,?_,?_⟩
  · by_contra ne;exact sep (second.along _ ne).1
  · by_contra ne;exact sep (first.along _ ne).2
  · intro a ne
    by_contra n
    have moved : τ (τ a) ≠ τ a := fun f => ne (τ.injective f)
    exact sep ((second.along _ moved).1.trans (first.along _ n).2)

omit [Fintype G] [Fintype I] in
/-- Three actual endpoint awards. The asymmetric nonreach hypotheses are
sufficient; the paths are not required to be disjoint as an extra input. -/
theorem three_counter (sel : Selected v C rank {p,t,m} O) (S : Patch C P T H)
    (old : ∀ a, Buys v P T H a (value v a (O a)))
    (first : Route (Arrow v O) p k σ) (second : Route (Arrow v O) t j τ)
    (third : Route (Arrow v O) m i ρ)
    (st : ¬ Walk (Arrow v O) t k) (sm : ¬ Walk (Arrow v O) m k)
    (tm : ¬ Walk (Arrow v O) m j)
    (buyP : value v k (O k) < value v k P)
    (buyT : value v j (O j) ≤ value v j T)
    (buyH : value v i (O i) ≤ value v i H) : False := by
  obtain ⟨tk,ft,ft'⟩ := apart first second st
  obtain ⟨rk,fm,fm'⟩ := apart first third sm
  obtain ⟨rj,gm,gm'⟩ := apart second third tm
  let π := (ρ.trans τ).trans σ
  have fk : π k = p := by simp [π,rk,tk,first.endslot]
  have fj : π j = t := by simp [π,rj,second.endslot,ft]
  have fi : π i = m := by simp [π,third.endslot,gm,fm]
  refine counter sel S old fk fj fi ?_ buyP buyT buyH
  intro a ak aj ai
  change value v a (O a) ≤ value v a (O (σ (τ (ρ a))))
  by_cases ra : ρ a = a
  · rw [ra]
    by_cases ta : τ a = a
    · rw [ta]
      rcases first.loose a ak with eq|edge
      · rw [eq]
      · exact le_of_lt edge
    rw [ft' a ta]
    exact le_of_lt ((second.loose a aj).resolve_left ta)
  rw [gm' a ra,fm' a ra]
  exact le_of_lt ((third.loose a ai).resolve_left ra)

omit [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G] in
/-- Any source other than the starting slot is avoided. -/
theorem fix_source (path : Route (Arrow v O) p k σ) (src : Source v O i) (pi : p ≠ i) :
    σ i = i := by
  by_contra n
  exact pi (src.no_entry (path.along i n).1)

#print axioms two_counter
#print axioms three_counter

end
end EFXNPlusFive.CommonTopMenu

