import EFXNPlusFive.CommonPlainInlet

/-! Strict outside offers and strict home marks must intersect, even
when only the home prices (not the old exterior prices) buy the
offer's heads. Shrink a failing exterior head at the old receipts. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

theorem home_minimal (nn : ∀ i x, 0 ≤ v i x) (out : ¬ Home v O t i)
    (want : value v i (O i) < value v i S)
    (bank : ∀ j, Home v O t j → Heads v j S (value v j (O j))) :
    ∃ D ⊆ S, D.Nonempty ∧ Early.Guarded v O D ∧
      ∃ k, ¬ Home v O t k ∧ value v k (O k) < value v k D := by
  obtain ⟨D,sub,has,⟨k,strict⟩,guard⟩ := Early.minimal_ticket nn S ⟨i,want⟩
  refine ⟨D,sub,has,guard,?_⟩
  by_cases eq : D = S
  · exact ⟨i,out,by rwa [eq]⟩
  obtain ⟨y,ys,yd⟩ := not_subset.mp (show ¬ S ⊆ D from fun back => eq (Subset.antisymm sub back))
  have smaller : D ⊆ S.erase y :=
    fun z zd => mem_erase.mpr ⟨fun e => yd (e ▸ zd),sub zd⟩
  exact ⟨k,fun home => not_lt_of_ge ((mono_value nn k smaller).trans (bank k home y ys)) strict,strict⟩

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_origin (hm : Home v O t m) (out : ¬ Home v O t i) : Home v O p i := by
  rcases s.origins i with path|path|path
  · exact path
  · exact (out path).elim
  exact (out (hm.trans path)).elim

theorem plain_meet (hm : Home v O t m) (outside : ¬ Home v O t i)
    (want : value v i (O i) < value v i S)
    (bank : ∀ j, Home v O t j → Heads v j S (value v j (O j)))
    (mark : Wants v O t T) (tc : T.card = 2)
    (left : S ⊆ O p ∪ insert g (O t)) (right : T ⊆ O p ∪ insert g (O t)) :
    ¬ Disjoint S T := by
  intro apart
  obtain ⟨D,sub,ne,paid,k,out,bid⟩ := home_minimal s.trial.nn outside want bank
  obtain ⟨j,tj,claim⟩ := mark
  have known : O p ∪ insert g (O t) ⊆ C :=
    union_subset s.plain_base.swap.core_middle s.plain_base.core_middle
  have dc := (sub.trans left).trans known
  have inside := right.trans known
  have count : 2 ≤ D.card := by
    by_contra! small
    obtain ⟨x,eq⟩ := card_eq_one.mp (show D.card = 1 by have := card_pos.mpr ne; omega)
    have cap := s.paid.paid k x (dc (by rw [eq];simp))
    exact not_lt_of_ge cap (by simpa only [eq,value,sum_singleton] using bid)
  have local' (y) (hy : y ∈ D ∪ T) : y ∈ O p ∨ y ∈ O t ∨ ∀ l, y ∉ O l := by
    rcases mem_union.mp ((union_subset (sub.trans left) right) hy) with yp|yt
    · exact Or.inl yp
    exact Or.inr ((mem_insert.mp yt).elim (fun e => Or.inr (e.symm ▸ s.spare.free)) Or.inl)
  exact s.trial.no_dual (by simp) (by simp) (distinct s.paid).1 dc inside count tc.ge
    (apart.mono_left sub) local' paid (pair_guard inside tc s.paid.paid)
    (s.plain_origin hm out) tj out bid claim.le

theorem plain_support (parts : Parts C P Q (O m)) : P ⊆ O p ∪ insert g (O t) := by
  rw [← parts.same_left s.plain_base]
  exact subset_union_left

theorem plain_block (hm : Home v O t m)
    (pose : Pose v O p t m D (O m) A σ) (outside : ¬ Home v O t i)
    (want : value v i (A i) < value v i S)
    (bank : Early.Guarded v A S)
    (mark : Wants v O t T) (tc : T.card = 2)
    (left : S ⊆ O p ∪ insert g (O t)) (right : T ⊆ O p ∪ insert g (O t)) :
    ¬ Disjoint S T :=
  s.plain_meet hm outside ((pose.rise i).trans_lt want)
    (fun j tj => by rw [← pose.home j tj];exact bank j) mark tc left right

theorem plain_old_g (hm : Home v O t m) (ab : O p = {a,b}) (yt : y ∈ O t)
    (complaint : Wants v O t {b,y}) (xt : x ∈ O t) (xy : x ≠ y) :
    Whole v O {x,g} := by
  intro i
  apply le_of_not_gt
  intro want
  have bp : b ∈ O p := by rw [ab];simp
  have bx : b ≠ x := fun e => (distinct s.paid).1 (s.paid.unique _ _ _ bp (e.symm ▸ xt))
  have by' : b ≠ y := fun e => (distinct s.paid).1 (s.paid.unique _ _ _ bp (e.symm ▸ yt))
  have bg : b ≠ g := fun e => s.spare.free p (e ▸ bp)
  have yg : y ≠ g := fun e => s.spare.free t (e ▸ yt)
  have xg : x ≠ g := fun e => s.spare.free t (e ▸ xt)
  have out := (s.pair_location xt want).2.1
  have cap := pair_guard (insert_subset ((s.paid.active t (by simp)).2 xt)
    (singleton_subset_iff.mpr s.spare.mem)) (card_pair xg) s.paid.paid
  exact s.plain_meet hm out want (fun i _ => cap i) complaint (card_pair by')
    (by simp [insert_subset,xt]) (by simp [insert_subset,bp,yt])
    (by simp [bx,xy.symm,bg,yg])

end TwoLow
end EFXNPlusFive.CommonTopMenu
