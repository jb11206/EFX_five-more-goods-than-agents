import EFXNPlusFive.CommonInnerCap

/-! Actual paid-pair returns from the h+g winner in the expensive
centre case. The omitted atom of E is specified by cardinality, not
by a guessed arm. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A W : I → Finset G} {C Q : Finset G}
  {p t m r j : I} {rank : I → ℕ} {h u g c z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem high_stock (sub : Q ⊆ insert u (O p)) (two : Q.card = 2) :
    ∃ b, let X : Finset G := {h,g}
      X ⊆ C ∧ Q ⊆ C ∧ b ∈ C ∧ X.card = 2 ∧
        Disjoint X Q ∧ Disjoint X (O t) ∧ Disjoint Q (O t) ∧
        b ∉ X ∧ b ∉ Q ∧ b ∉ O t ∧ X ∪ (O t ∪ Q) ∪ {b} = C := by
  classical
  let E := insert u (O p)
  let X : Finset G := {h,g}
  have nine : E.card = 3 := by
    change (insert u (O p)).card = 3
    have free : u ∉ O p := fun yes => (distinct s.paid).2.1
      (s.paid.unique p m u yes (by rw [s.topPair]; simp))
    rw [card_insert_of_notMem free,s.pair]
  have one : (E \ Q).card = 1 := by rw [card_sdiff_of_subset sub,nine,two]
  obtain ⟨b,eq⟩ := card_eq_one.mp one
  have bE : b ∈ E := (mem_sdiff.mp (show b ∈ E \ Q by simp [eq])).1
  have bQ : b ∉ Q := (mem_sdiff.mp (show b ∈ E \ Q by simp [eq])).2
  have parts := s.pad_parts
  have XC := insert_subset s.highest.label (singleton_subset_iff.mpr s.spare.mem)
  have EC : E ⊆ C := fun x hx => (parts.cover x).mpr (Or.inl hx)
  refine ⟨b,XC,sub.trans EC,EC bE,card_pair s.hg,?_,?_,?_,parts.ph b bE,bQ,parts.pt b bE,?_⟩
  · exact disjoint_left.mpr (fun x a q => parts.ph x (sub q) a)
  · exact disjoint_left.mpr (fun x a t => parts.th x t a)
  · exact disjoint_left.mpr (fun x a t => parts.pt x (sub a) t)
  ext x
  rw [parts.cover x]
  simp only [mem_union,mem_singleton]
  constructor
  · rintro ((h|t|q)|rfl)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl t)
    · exact Or.inl (sub q)
    exact Or.inl bE
  rintro (xE|xT|xX)
  · by_cases xQ : x ∈ Q
    · exact Or.inl (Or.inr (Or.inr xQ))
    have member : x ∈ E \ Q := mem_sdiff.mpr ⟨xE,xQ⟩
    rw [eq,mem_singleton] at member
    exact Or.inr member
  · exact Or.inl (Or.inr (Or.inl xT))
  exact Or.inl (Or.inl xX)

/-- With h+g already on the left, no bare source can supply a mixed
pair in the expensive centre case. A sufficiently cheap z is padded
beside the dear pair K at m; an expensive z goes to m instead, after
the real mixed offer sells to its claimant. -/
theorem high_winner_no_bare (pose : Pose v O p t m {h,g} (O m) A σ)
    (hm : Home v O t m) (src : OuterSource v O t A r)
    (bare : A r = {z}) (zC : z ∉ C) (tLow : value v m (O t) ≤ v m h)
    (sub : Q ⊆ insert u (O p)) (two : Q.card = 2) (price : v m h ≤ value v m Q)
    (cp : c ∈ O p) (path : Walk (Away v O t A) r j) (out : ¬ Home v O t j)
    (bid : value v j (A j) < value v j {c,u}) : False := by
  apply s.trial.no
  by_cases small : v m z ≤ value v m Q
  · obtain ⟨b,xc,qc,bc,x2,xq,xt,qt,bx,bq,bt,part⟩ := s.high_stock sub two
    exact s.keep_with_inventory pose hm src bare zC tLow price small
      xc qc x2 two xq xt qt bc bx bq bt part
  have hi : v m h ≤ v m z := price.trans (le_of_not_ge small)
  have cu : c ≠ u := fun e =>
    (distinct s.paid).2.1 (s.paid.unique p m c cp (by rw [s.topPair,e]; simp))
  have Csub : ({c,u} : Finset G) ⊆ insert u (O p) := by simp [insert_subset,cp]
  obtain ⟨b,xc,qc,bc,x2,xq,xt,qt,bx,bq,bt,part⟩ := s.high_stock Csub (card_pair cu)
  obtain ⟨W,step⟩ := give pose.clear path out bid
  exact s.shift_with_inventory pose hm src bare zC tLow hi step
    xc qc bc x2 (card_pair cu) xq xt qt bx bq bt part

end TwoLow
#print axioms TwoLow.high_stock
#print axioms TwoLow.high_winner_no_bare
end EFXNPlusFive.CommonTopMenu
