import EFXNPlusFive.CommonHighRequest

/-!
# A retained pair leaves a uniformly low cut [1481] §1

Choose a maximum among real one-ticket poses with their true
pre-creation or original head witnesses. The residual pool contains
a high admissible seed. A bare stop rules out every high pair in
that pool by a pre-creation return.
-/
namespace EFXNPlusFive.CommonReach
open Finset CommonTopMenu CommonTopRepair CommonJoint
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P D Q J M : Finset G} {O A B : I → Finset G}
  {h x z : G} {p d m s k : I} {rank : I → ℕ} {σ τ : Equiv.Perm I}

structure Ready (v : I → G → ℝ) (C : Finset G) (O : I → Finset G) (d m : I)
    (h : G) (P Q : Finset G) (A : I → Finset G) : Prop where
  parts : Parts C P Q (O m)
  size : 2 ≤ P.card
  guard : Early.Guarded v A P
  seed : ∃ i, v i h ≤ value v i Q ∧ Heads v i P (value v i Q)
  history : Early.Guarded v O P ∨ ∃ V, Prior v C P h O d V

omit [Fintype G] in
theorem recut (old : Parts C P Q M) (sub : J ⊆ Q) :
    Parts C J (P ∪ (Q \ J)) M := by
  refine ⟨?_,?_,fun y hy => old.th y (sub hy),?_⟩
  · intro y
    have h : y ∈ J → y ∈ Q := fun hy => sub hy
    rw [old.cover,mem_union,mem_sdiff]
    tauto
  · intro y yj hy
    rcases mem_union.mp hy with yp|rem
    · exact old.pt y yp (sub yj)
    exact (mem_sdiff.mp rem).2 yj
  intro y hy
  rcases mem_union.mp hy with yp|rem
  · exact old.ph y yp
  exact old.th y (mem_sdiff.mp rem).1

namespace Setup
variable (a : Setup v C rank O p d m h)
include a

theorem side_pair (parts : Parts C P Q (O m)) (size : 2 ≤ P.card)
    (sub : J ⊂ Q) (jc : 2 ≤ J.card) : P.card = 2 ∨ J.card = 2 := by
  have sz := parts_size parts
  have gap := card_lt_card sub
  rw [a.eight,a.two] at sz
  omega

theorem improve (pose : Pose v O p d m P (O m) A σ) (ready : Ready v C O d m h P Q A)
    (sub : J ⊂ Q) (jc : 2 ≤ J.card) (guard : Early.Guarded v A J)
    (step : Slide v O d A B s J) (act : σ s = p) :
    Ready v C O d m h J (P ∪ (Q \ J)) B := by
  obtain ⟨x,_,stock⟩ := a.choose_stock ready.parts ready.size sub jc
  refine ⟨recut ready.parts sub.le,jc,guard_up guard step.better.rise,?_,?_⟩
  · have inc : value v s (A s) ≤ value v s (P ∪ (Q \ J)) :=
      mono_value a.state.nn s (by rw [pose.left act];exact subset_union_left)
    exact ⟨s,((a.cap s).trans (pose.rise s)).trans inc,fun y hy => (guard s y hy).trans inc⟩
  rcases a.side_pair ready.parts ready.size sub jc with pc|pair
  · exact .inr ⟨A,a.prior pose stock pc guard⟩
  exact .inl (pair_guard stock.patch.middle.2 pair a.state.paid.paid)

theorem peak (start : ∃ P Q A σ, Pose v O p d m P (O m) A σ ∧ Ready v C O d m h P Q A) :
    ∃ P Q, Parts C P Q (O m) ∧ 2 ≤ P.card ∧
      ∀ k, Home v O d k → value v k P < v k h ∧
        ∀ K ⊆ Q, K.card = 2 → value v k K < v k h := by
  let legal (P : Finset G) (A : I → Finset G) := ∃ Q, Ready v C O d m h P Q A
  obtain ⟨P,Q,A,σ,pose,init⟩ := start
  obtain ⟨P,A,σ,pose,⟨Q,ready⟩,maximum⟩ :=
    choose_inner legal ⟨P,A,σ,pose,Q,init⟩
  refine ⟨P,Q,ready.parts,ready.size,?_⟩
  intro k home
  rcases pose.proper_request a.state.toSelected a.state.nn ready.guard
      (a.guard_m pose.rise) a.inside Q ready.parts.core_middle
      (fun J sub jc => ready.parts.into ready.size jc a.two.ge sub) with
    done|⟨J,i,s,B,sub,jc,guard,_,_,src,step,who⟩
  · obtain ⟨pl,ql⟩ := a.full_low pose ready.parts ready.guard done ready.seed ready.history k home
    exact ⟨pl,fun _ ks _ => (mono_value a.state.nn _ ks).trans_lt ql⟩
  rcases who with act|⟨z,zc,old,_⟩
  · obtain ⟨τ,new⟩ := pose.shift_left act step
    exact (maximum J B τ new ⟨_,a.improve pose ready sub jc guard step act⟩
      ⟨step.better.rise,step.improved⟩).elim
  obtain ⟨x,_,stock⟩ := a.choose_stock ready.parts ready.size sub jc
  have costs : value v k P < v k h ∧ value v k J < v k h ∧ value v k {z,x} < v k h := by
    rcases a.side_pair ready.parts ready.size sub jc with pc|pair
    · exact a.bare_new pose stock src zc old step pc guard k home
    exact a.bare_old pose stock src zc old step pair ready.guard ready.history k home
  have pure := (atom_le a.state.nn k (show z ∈ ({z,x} : Finset G) by simp)).trans_lt costs.2.2
  refine ⟨costs.1,?_⟩
  intro K kq kc
  have proper : K ⊂ Q := by
    have gap := card_lt_card sub
    exact ⟨kq,fun back => by have := card_le_card back;omega⟩
  obtain ⟨y,_,ks⟩ := a.choose_stock ready.parts ready.size proper kc.ge
  apply lt_of_not_ge
  intro high
  exact a.prepad pose ks src zc old ready.guard
    (a.guard_pair ks.patch.middle.2 kc pose.rise) home high (pure.le.trans high)
    (fun y hy => (self_heads a.state.nn k P y hy).trans (costs.1.le.trans high))

end Setup
#print axioms Setup.peak
end EFXNPlusFive.CommonReach
