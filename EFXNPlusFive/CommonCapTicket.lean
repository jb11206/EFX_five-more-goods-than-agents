import EFXNPlusFive.CommonCapMarket
import EFXNPlusFive.CommonPrivate

/-! The changed ticket is selected with its releasing seat last.
A positive original buyer forces a genuine private bare start.
Source payments below refer to the selected current receipts. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem Only.before (oi : Only v O p m i) (ji : Walk (Arc v O) j i) :
    Only v O p m j := ⟨fun pj => oi.1 (pj.trans ji),fun mj => oi.2 (mj.trans ji)⟩

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem Only.ne (oi : Only v O p m i) : i ≠ p ∧ i ≠ m :=
  ⟨fun e' => oi.1 (e' ▸ (.refl : Home v O p p)),fun e' => oi.2 (e' ▸ (.refl : Home v O m m))⟩

abbrev Book (v : I → G → ℝ) (O : I → Finset G) (p t m : I) (R P : Finset G)
    (σ : Equiv.Perm I) := Chosen v O t (Only v O p m) (Trade v O p R) P σ

namespace Large
variable (L : Large v C rank O p t m h u g R e)
include L

theorem at_t : Only v O p m t :=
  ⟨fun pt => (distinct L.paid).1 (L.tsource.no_entry pt),
    fun mt => (distinct L.paid).2.2.symm (L.tsource.no_entry mt)⟩

theorem start : ∃ P σ, Book v O p t m R P σ := by
  obtain ⟨a,_,i,oi,_,bid,ok⟩ := L.initial
  obtain ⟨σ,D⟩ := mount_of_path L.trial.clear ok (L.to_t oi) (fun _ path => oi.before path) bid
  exact choose_mount ⟨_,σ,D⟩

theorem positive (D : Book v O p t m R P σ) : σ t ≠ t := by
  intro stay
  obtain ⟨a,ha,i,oi,_,bid,ok⟩ := L.initial
  obtain ⟨τ,E⟩ := mount_of_path L.trial.clear ok (L.to_t oi) (fun _ path => oi.before path) bid
  have same (j : I) (jt : j ≠ t) : seated O t P σ j = O j := by
    have sj : σ j = j := by
      by_contra moved
      exact (D.chain L.trial.clear jt moved).1 stay
    rw [seated_off (show σ j ≠ t by rwa [sj]),sj]
  let j := τ.symm t
  have slot : τ j = t := τ.apply_symm_apply t
  have buy := E.buyer slot
  have jt : j ≠ t := fun e' => (L.cheap a ha).not_gt (e' ▸ buy)
  refine D.forbid E (fun r rt => by rw [same r rt];exact E.gain r) ⟨j,?_⟩
  rwa [same j jt,seated_at slot]

theorem private_bare (D : Book v O p t m R P σ) :
    ∃ q, q ∉ C ∧ seated O t P σ t = {q} ∧
      ∀ i, v i q ≤ value v i (seated O t P σ i) := by
  have st := L.positive D
  obtain ⟨sp,sm⟩ := (D.stays _ L.at_t).ne
  obtain ⟨q,qc,old⟩ := L.paid.bare (σ t) (by simp [sp,st,sm])
  have receipt : seated O t P σ t = {q} := by rw [seated_off st,old]
  refine ⟨q,qc,receipt,?_⟩
  intro i
  by_cases it : i = t
  · rw [it,receipt,value,sum_singleton]
  have pay := D.private_first L.trial.clear L.at_t (fun _ _ out path => out.before path)
    (fun _ out => L.to_t out) st i it
  rw [old,value,sum_singleton] at pay
  exact pay.trans (D.gain i)

theorem request (D : Book v O p t m R P σ) (ok : Trade v O p R Q)
    (oi : Only v O p m i) (bid : value v i (seated O t P σ i) < value v i Q) :
    ∃ s q, s ≠ p ∧ q ∉ C ∧ seated O t P σ s = {q} ∧
      (∀ j, v j q ≤ value v j (seated O t P σ j)) ∧
      Walk (OnSide (Only v O p m) (Arc v (seated O t P σ))) s i := by
  obtain ⟨s,src,path⟩ := source_path D.clear i
  have os := OnSide.backward path oi
  have st : σ s ≠ t := fun eq => (D.switch_forbidden eq os ok path).not_gt bid
  obtain ⟨sp,sm⟩ := (D.stays s os).ne
  obtain ⟨q,qc,old⟩ := L.paid.bare (σ s) (by simp [sp,st,sm])
  have receipt : seated O t P σ s = {q} := by rw [seated_off st,old]
  refine ⟨s,q,os.ne.1,qc,receipt,?_,path⟩
  intro j
  by_cases oj : Only v O p m j
  · have paid : value v j (seated O t P σ s) ≤ value v j (seated O t P σ j) :=
      le_of_not_gt (fun e' => src j ⟨oj,os,e'⟩)
    rwa [receipt,value,sum_singleton] at paid
  have paid : value v j (O (σ s)) ≤ value v j (O j) :=
    le_of_not_gt (fun e' => oj ((D.stays s os).before (.single e')))
  rw [old,value,sum_singleton] at paid
  exact paid.trans (D.gain j)

end Large
#print axioms Large.private_bare
#print axioms Large.request
end
end EFXNPlusFive.CommonTopMenu
