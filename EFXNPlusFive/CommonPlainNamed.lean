import EFXNPlusFive.CommonPlainLabels

/-! The labelled plain split with its true pose and eligibility
maximum. At the pair/quartet stop b+u must be desired on the old
home side. Otherwise both sides are triples and mount separately. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_mark (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g}) :
    ∃ a b j, O p = {a,b} ∧ a ≠ b ∧ Home v O t j ∧ ¬ Home v O p j ∧
      j ≠ t ∧ j ≠ m ∧ value v j (O j) < value v j {a,g} := by
  obtain ⟨_,_,a,ap,j,tj,np,nm,want,_⟩ := s.layout.low_sources
  obtain ⟨b,ne,ab⟩ := split_pair s.pair ap
  refine ⟨a,b,j,ab,ne,tj,np,?_,fun e => nm (e ▸ (.refl : Home v O m m)),want⟩
  intro jt
  subst j
  obtain ⟨z,D,N,A,σ,_,_,_,d,_⟩ := s.plain_inlet hm hx bid
  have bad := s.inside_mixed_closed hm hx bid
  obtain ⟨P,Q,pa,low⟩ := s.pair_plain_low hm bad d.pose d.parts d.pair d.seed
  obtain ⟨lp,lq⟩ := low t .refl
  have total := add_lt_add lp lq
  rw [pa.same_value s.plain_base] at total
  have split : value v t (O p) + value v t (insert g (O t)) =
      value v t (insert g (O p)) + value v t (O t) := by
    simp only [value,sum_insert (s.spare.free t),sum_insert (s.spare.free p)]
    rw [add_left_comm,add_assoc]
  rw [split] at total
  have sub : ({a,g} : Finset G) ⊆ insert g (O p) := by simp [insert_subset,ap]
  have high := s.paid.paid t h s.highest.label
  exact not_lt_of_ge (add_le_add (high.trans (want.le.trans (mono_value s.trial.nn t sub))) high) total

theorem plain_named_cases (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (ab : O p = {a,b}) (mark : Wants v O t {a,g})
    (d : PlainPair v C O p t m (fun A => A p = {z}) P Q A σ)
    (quiet : ∀ k, k ≠ p → v k z ≤ value v k (O k)) (big : v m h ≤ v m z) :
    Whole v O {b,g} ∧
      ((Wants v O t {b,u} ∧ ∃ x ∈ O t, P = {a,x} ∧ Q = insert b (insert g ((O t).erase x)) ∧
        Early.Guarded v A Q ∧ ∀ j, j = p ∨ Home v O t j →
          value v j P < v j h ∧ value v j Q < v j h) ∨
      (∃ x ∈ O t, PlainSeat v O p t m h z A {b,g,x} ∧
        PlainSeat v O p t m h z A (insert a ((O t).erase x)))) := by
  rcases s.pair_plain_cases hm bad (hold_private s.paid quiet) d with ⟨guard,low⟩|⟨K,y,B,τ,sh⟩
  · have both (j : I) (side : j = p ∨ Home v O t j) :
        value v j P < v j h ∧ value v j Q < v j h := by
      rcases side with rfl|tj
      · exact s.pair_centre_low hm bad d big guard low
      exact low j tj
    have old := pair_guard d.parts.swap.core_middle d.pair s.paid.paid
    have seat : PlainSeat v O p t m h z A P :=
      ⟨⟨A,σ,d.pose,d.keep,fun _ => le_rfl⟩,
        s.plain_old_buyer d.pose d.parts.swap.core_middle d.pair.ge d.keep hm,
        fun j side => (both j side).1,fun j => Heads.raise (old j) (d.pose.rise j),fun j _ => old j⟩
    have cheap := (both p (.inl rfl)).2
    obtain ⟨bg,x,xt,eq,rest⟩ := s.plain_pair_labels hm ab mark d.parts d.pair seat cheap
    refine ⟨bg,Or.inl ⟨?_,x,xt,eq,rest,guard,both⟩⟩
    unfold HomeMixed at bad
    push Not at bad
    obtain ⟨k,tk,c,cp,offer⟩ := bad
    have away := s.plain_handback hm tk cp offer d big guard low cheap
    have cb : c = b := by
      rw [ab,mem_insert,mem_singleton] at cp
      exact cp.resolve_left (fun yes => away (by rw [eq,yes];simp))
    exact ⟨k,tk,by rwa [← cb]⟩
  obtain ⟨left,right⟩ := s.plain_double hm bad sh quiet big
  have parts := d.parts.complement sh.remain sh.xk
  have three : (insert y P).card = 3 := by rw [card_insert_of_notMem sh.xp,d.pair]
  rcases s.plain_separate ab parts (left.low p (.inl rfl)) (right.low p (.inl rfl)) with split|split
  · obtain ⟨bg,x,xt,one,two⟩ := s.plain_triple_labels hm ab mark parts.swap three right left split.1 split.2
    exact ⟨bg,Or.inr ⟨x,xt,one ▸ right,two ▸ left⟩⟩
  obtain ⟨bg,x,xt,one,two⟩ := s.plain_triple_labels hm ab mark parts sh.triple left right split.1 split.2
  exact ⟨bg,Or.inr ⟨x,xt,one ▸ left,two ▸ right⟩⟩

theorem plain_named (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (ab : O p = {a,b}) (mark : Wants v O t {a,g})
    (d : PlainPair v C O p t m (fun A => A p = {z}) P Q A σ)
    (quiet : ∀ k, k ≠ p → v k z ≤ value v k (O k)) (big : v m h ≤ v m z) :
    Whole v O {b,g} ∧
      (Wants v O t {b,u} ∨ (∃ x ∈ O t, PlainSeat v O p t m h z A {b,g,x} ∧
        PlainSeat v O p t m h z A (insert a ((O t).erase x)))) :=
  (s.plain_named_cases hm bad ab mark d quiet big).imp_right (fun stop => stop.imp_left And.left)

end TwoLow
end EFXNPlusFive.CommonTopMenu
