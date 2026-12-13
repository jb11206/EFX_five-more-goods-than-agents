import EFXNPlusFive.CommonPlainSponsor

/-! An actual G ticket must be a source, and any proper request
has to meet every strictly desired old home pair. This uses no
independent assumption about the exterior ticket's orientation. -/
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

theorem plain_forced (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u) (hx : x ∈ O t)
    (pose : Pose v O p t m {x,g} (O m) A σ) (bare : A p = {z}) (big : v m h ≤ v m z) :
    Whole v A {x,g} ∧
      ∃ J k r B, J ⊂ (O p ∪ (O t).erase x) ∧ 2 ≤ J.card ∧ Early.Guarded v A J ∧
        ¬ Home v O t k ∧ value v k (A k) < value v k J ∧
        OuterSource v O t A r ∧ Slide v O t A B r J ∧ σ r = p := by
  let base := s.inside_setup hm
  let Q := O p ∪ (O t).erase x
  have parts := s.plain_g_parts hx
  have xg : x ≠ g := fun e => s.spare.free t (e ▸ hx)
  have pc := card_pair xg
  have pay := base.guard_pair parts.swap.core_middle pc pose.rise
  have old := pair_guard parts.swap.core_middle pc s.paid.paid
  rcases s.active_only hm bad pose parts pc.ge pay (.inl old) with stop|move
  · have want : value v p (O p) ≤ value v p Q := mono_value s.trial.nn p subset_union_left
    have high := (base.cap p).trans want
    have cheap := base.pair_heads_at parts.swap.core_middle pc
    have low := base.full_low pose parts pay stop
      ⟨p,high,Heads.raise (cheap p) high⟩ (.inl old)
    obtain ⟨V,test⟩ := s.plain_test hm bad pose parts (Subset.refl _) pc.ge bare big pay stop low
    have out : ¬ Home v O t p := fun path => (distinct s.paid).1 (s.psource.no_entry path).symm
    exact (not_lt_of_ge high (s.plain_test_pair hm test parts pc ⟨p,out,want⟩).2).elim
  refine ⟨?_,move⟩
  obtain ⟨_,_,r,_,_,_,_,_,_,src,_,slot⟩ := move
  intro j
  by_cases home : Home v O t j
  · exact (s.shut_x hx j home).trans (pose.rise j)
  rw [← pose.left slot]
  exact src.2 j home

theorem plain_b_left (hm : Home v O t m) (ab : O p = {a,b}) (ne : a ≠ b)
    (mark : Wants v O t {a,g}) (yt : y ∈ O t) (io : ¬ Home v O t i) :
    value v i {b,y} ≤ value v i (O i) := by
  apply le_of_not_gt
  intro claim
  obtain ⟨j,tj,want⟩ := mark
  have yg : y ≠ g := fun e => s.spare.free t (e ▸ yt)
  exact s.trial.no_crossed_arms (by simp) (by simp) (distinct s.paid).1
    (by rw [ab];simp) (by rw [ab];simp) ne.symm yt s.spare.mem (.inr s.spare.free) yg
    (s.plain_origin hm io) tj io claim want.le

theorem plain_fixed_request (hm : Home v O t m)
    (ab : O p = {a,b}) (mark : Wants v O t {a,g}) (hx : x ∈ O t)
    (opp : Wants v O t {b,x}) (pose : Pose v O p t m {x,g} (O m) A σ)
    (sub : J ⊂ (O p ∪ (O t).erase x)) (guard : Early.Guarded v A J)
    (out : ¬ Home v O t k) (want : value v k (A k) < value v k J) :
    O p ⊆ J ∧ J.card = 3 ∧
      ∃ y ∈ O t, y ≠ x ∧ (O p ∪ (O t).erase x) = insert y J ∧ y ∉ J := by
  let U := O p ∪ (O t).erase x
  have parts := s.plain_g_parts hx
  have support := sub.le.trans (s.plain_support parts.swap)
  have ap : a ∈ O p := by rw [ab];simp
  have bp : b ∈ O p := by rw [ab];simp
  have ag : a ≠ g := fun e => s.spare.free p (e ▸ ap)
  have bx : b ≠ x := fun e => (distinct s.paid).1 (s.paid.unique _ _ _ bp (e.symm ▸ hx))
  have xg : x ≠ g := fun e => s.spare.free t (e ▸ hx)
  have nj : g ∉ J := fun h' => parts.pt g (by simp) (sub.le h')
  have nx : x ∉ J := fun h' => parts.pt x (by simp) (sub.le h')
  have aj : a ∈ J := by
    by_contra miss
    exact s.plain_block hm pose out want guard mark (card_pair ag) support
      (by simp [insert_subset,ap]) (by simp [miss,nj])
  have bj : b ∈ J := by
    by_contra miss
    exact s.plain_block hm pose out want guard opp (card_pair bx) support
      (by simp [insert_subset,bp,hx]) (by simp [miss,nx])
  have pj : O p ⊆ J := by rw [ab];simp [insert_subset,aj,bj]
  have uc : U.card = 4 := by
    have count := parts_size parts
    have base := s.inside_setup hm
    rw [card_pair xg,base.two,base.eight] at count
    exact Nat.add_left_cancel (show 2 + U.card = 2 + 4 from by change 2 + (O p ∪ (O t).erase x).card = _; omega)
  have jt : J.card = 3 := by
    have lt : J.card < U.card := card_lt_card sub
    by_contra miss
    have eq := eq_of_subset_of_card_le pj (by rw [s.pair];omega)
    exact (not_lt_of_ge ((s.psource k).trans (pose.rise k))) (by rwa [eq])
  obtain ⟨y,yu,yj⟩ := not_subset.mp sub.2
  have ye := (mem_union.mp yu).resolve_left (fun yp => yj (pj yp))
  have eq : U = insert y J := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset yu sub.le)
    change U.card ≤ _
    rw [uc,card_insert_of_notMem yj,jt]
  exact ⟨pj,jt,y,mem_of_mem_erase ye,(mem_erase.mp ye).1,eq,yj⟩

end TwoLow
end EFXNPlusFive.CommonTopMenu
