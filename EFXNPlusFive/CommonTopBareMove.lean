import EFXNPlusFive.CommonTopBareReach

/-! A shifted candidate plus the released singleton at the hole
form a permutation of the original two bodies, the candidate and
the old bare stock. This is also valid when a spare label remains. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B Z : I → Finset G} {S X : Finset I} {Q J : Finset G} {q y : G} {s : I}

namespace Pose
variable (D : Pose v O p t m P H A σ)
include D

omit [Fintype G] [Fintype I] [DecidableEq G] in
theorem stock (U : PaidThree v C {p,t,m} O) (x : G) (xc : x ∉ C) :
    ∃ i, A i = {x} := by
  obtain ⟨j,hj⟩ := U.outside x xc
  have out : j ∉ ({p,t,m} : Finset I) := fun h' => xc ((U.active j h').2 hj)
  obtain ⟨q,_,eq⟩ := U.bare j out
  rw [eq,mem_singleton] at hj
  simp only [mem_insert,mem_singleton,not_or] at out
  exact ⟨σ.symm j,by rw [D.aside (by simpa using out.1) (by simpa using out.2.2),
    σ.apply_symm_apply,eq,hj]⟩

omit [Fintype G] [Fintype I] [DecidableEq G] in
theorem pile (U : PaidThree v C {p,t,m} O) (S : Patch C P Q H) :
    ∃ R, Deck C R (Function.update A t Q) := by
  have same : Function.update A t Q = fun i => board O p t m P Q H (σ i) := by
    funext i
    by_cases it : i = t
    · rw [it,Function.update_self,D.placed U Q]
    rw [Function.update_of_ne it,D.occupied Q it]
  rw [same]
  exact ⟨_,(S.deck_new U).permute σ⟩

omit [Fintype G] [Fintype I] [DecidableEq G] in
theorem release_pile (U : PaidThree v C {p,t,m} O) (S : Patch C P Q H)
    (eq : A s = {q}) (sc : Slide v O t A B s Q) :
    ∃ R, Deck C R (Function.update B t {q}) := by
  obtain ⟨R,K⟩ := D.pile U S
  obtain ⟨τ,frozen,move⟩ := sc.route
  have st : s ≠ t := fun e => sc.source (e ▸ (.refl : Home v O t t))
  let ρ := τ.trans (Equiv.swap s t)
  have same : Function.update B t ({q} : Finset G) = fun i => Function.update A t Q (ρ i) := by
    funext i
    by_cases it : i = t
    · simp [ρ,it,frozen.hole,st,eq]
    have nt : τ i ≠ t := fun e => it (τ.injective (e.trans frozen.hole.symm))
    rw [Function.update_of_ne it,move,Function.comp_apply]
    by_cases sm : τ i = s
    · simp [ρ,sm]
    simp [ρ,Equiv.swap_apply_of_ne_of_ne sm nt,sm,nt]
  rw [same]
  exact ⟨_,K.permute ρ⟩

omit [Fintype G] [Fintype I] in
theorem reserve (U : PaidThree v C {p,t,m} O)
    (prices : Early.Guarded v A P ∧ Early.Guarded v A H ∧ Early.Guarded v A Q)
    (j : I) : Early.Guarded v A (Function.update A t Q j) := by
  by_cases jt : j = t
  · rw [jt,Function.update_self]; exact prices.2.2
  rw [Function.update_of_ne jt]
  by_cases jp : σ j = p
  · rw [D.left jp];exact prices.1
  by_cases jm : σ j = m
  · rw [D.right U jm];exact prices.2.1
  rw [D.aside jp jm]
  exact fun i x hx => (U.efx i (σ j) x hx).trans (D.rise i)

omit [Fintype G] [Fintype I] [DecidableEq G] in
theorem pile_cases (U : PaidThree v C {p,t,m} O) (Q : Finset G) (j : I) :
    let Y := Function.update A t Q
    Y j = P ∨ Y j = H ∨ Y j = Q ∨ (∃ q, q ∉ C ∧ Y j = {q}) := by
  have tri := D.trident U Q
  by_cases jt : j = t
  · subst j;exact Or.inr (Or.inr (Or.inl tri.middle))
  by_cases jp : j = σ.symm p
  · subst j;exact Or.inl tri.left
  by_cases jm : j = σ.symm m
  · subst j;exact Or.inr (Or.inl tri.right)
  exact Or.inr (Or.inr (Or.inr (tri.other _ jt jp jt jm)))

omit [Fintype G] [Fintype I] [DecidableEq G] in
theorem release_cases (U : PaidThree v C {p,t,m} O)
    (out : q ∉ C) (sc : Slide v O t A B s Q) (j : I) :
    let Y := Function.update B t ({q} : Finset G)
    Y j = P ∨ Y j = H ∨ Y j = Q ∨ (∃ q, q ∉ C ∧ Y j = {q}) := by
  by_cases jt : j = t
  · exact Or.inr (Or.inr (Or.inr ⟨q,out,by simp [jt]⟩))
  obtain ⟨τ,pin,move⟩ := sc.route
  have nt : τ j ≠ t := fun ne => jt (τ.injective (ne.trans pin.hole.symm))
  by_cases ns : τ j = s
  · exact Or.inr (Or.inr (Or.inl (by simp [jt,move,ns])))
  simpa only [Function.update_of_ne jt,move,Function.comp_apply,Function.update_of_ne ns,
    Function.update_of_ne nt] using D.pile_cases U Q (τ j)

end Pose

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem bare_bill (K : Deck C S Z) (out : q ∉ C)
    (stock : ∀ j, Z j = P ∨ Z j = H ∨ Z j = Q ∨ (∃ q, q ∉ C ∧ Z j = {q}))
    (bill : ∀ i, v i h ≤ value v i (Z i) ∧ v i q ≤ value v i (Z i) ∧
      Buys v P Q H i (value v i (Z i))) : False := by
  have bank : Bank v C Z := fun i x hx => (L.highest.best i x hx).trans (bill i).1
  have efx : LiteralEFX v Z := by
    intro i j
    change Heads v i (Z j) (value v i (Z i))
    rcases stock j with e|e|e|⟨x,_,e⟩
    · rw [e];exact (bill i).2.2.1
    · rw [e];exact (bill i).2.2.2.2
    · rw [e];exact (bill i).2.2.2.1
    rw [e];exact bare_heads ((L.trial.nn i h).trans (bill i).1)
  exact L.bare_free (K.paid bank efx) out (fun i => (bill i).2.1)

theorem source_small (D : Pose v O p t m P H A σ)
    (S : Patch C P Q H) (source : Whole v A {q}) (out : q ∉ C)
    (prices : ∀ i, Buys v P Q H i (value v i (A i)))
    (cap : v t h ≤ value v t Q) (suff : v t q ≤ value v t Q)
    (buy : Buys v P Q H t (value v t Q)) : False := by
  obtain ⟨R,K⟩ := D.pile L.paid S
  apply L.bare_bill K out (D.pile_cases L.paid Q)
  intro i
  by_cases it : i = t
  · rw [it,Function.update_self];exact ⟨cap,suff,buy⟩
  rw [Function.update_of_ne it]
  have paid := source i
  rw [value,sum_singleton] at paid
  exact ⟨(L.paid.paid i h L.h_core).trans (D.rise i),paid,prices i⟩

theorem source_large (D : Pose v O p t m P H A σ)
    (S : Patch C P Q H) (source : Whole v A {q}) (out : q ∉ C)
    (prices : ∀ i, Buys v P Q H i (value v i (A i)))
    (act : Slide v O t A B s Q) (eq : A s = {q})
    (cap : v t h ≤ v t q) (buy : Buys v P Q H t (v t q)) : False := by
  obtain ⟨R,K⟩ := D.release_pile L.paid S eq act
  apply L.bare_bill K out (D.release_cases L.paid out act)
  intro i
  by_cases it : i = t
  · rw [it,Function.update_self,value,sum_singleton];exact ⟨cap,le_rfl,buy⟩
  rw [Function.update_of_ne it]
  have paid := source i
  rw [value,sum_singleton] at paid
  have rise := act.better.rise i
  exact ⟨((L.paid.paid i h L.h_core).trans (D.rise i)).trans rise,
    paid.trans rise,(prices i).mono rise⟩

/-- The other two anchors both pay at the hole, even if the new
candidate Q costs more than an atom at other rows. No old Q bill
is assumed: it suffices to have its heads paid before this shift. -/
theorem source_two (D : Pose v O p t m P H A σ)
    (S : Patch C P Q H) (source : Whole v A {q}) (out : q ∉ C)
    (act : Slide v O t A B s Q) (eq : A s = {q})
    (pa : ∀ i, Heads v i P (v i h)) (ha : ∀ i, Heads v i H (v i h))
    (guard : Early.Guarded v A Q)
    (tp : v t h ≤ value v t P ∧ Heads v t Q (value v t P))
    (th : v t h ≤ value v t H ∧ Heads v t Q (value v t H)) : False := by
  obtain ⟨R,K⟩ := D.release_pile L.paid S eq act
  have cases' := D.release_cases L.paid out act
  apply L.bare_double K out (Function.update_self ..) _ _ _ D.rise guard (D.stock L.paid)
  · intro j
    rcases cases' j with e|e|e|⟨l,_,e⟩
    · rw [e];exact Or.inr pa
    · rw [e];exact Or.inr ha
    · exact Or.inl e
    rw [e];exact Or.inr (fun i => bare_heads (L.trial.nn i h))
  · intro i it
    rw [Function.update_of_ne it]
    have rise := act.better.rise i
    have payment := source i
    rw [value,sum_singleton] at payment
    exact ⟨((L.paid.paid i h L.h_core).trans (D.rise i)).trans rise,
      fun x hx => (guard i x hx).trans rise,payment.trans rise⟩
  intro j hc
  rcases cases' j with e|e|e|⟨l,nc,e⟩
  · rw [e];exact Or.inr tp
  · rw [e];exact Or.inr th
  · exact Or.inl e
  exact (nc (hc (by rw [e];simp))).elim

end TwoLow

#print axioms TwoLow.source_small
#print axioms TwoLow.source_large
#print axioms TwoLow.source_two

end
end EFXNPlusFive.CommonTopMenu
