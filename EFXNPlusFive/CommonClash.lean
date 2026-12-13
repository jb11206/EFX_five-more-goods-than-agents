import EFXNPlusFive.CommonHighFrame

/-!
# A minimal *original* disputed subpacket

The post-shift strict claimant of J need not have paid its heads at
old prices. Take a possibly smaller packet and a possibly different
claimant at old prices. The disjointness arguments need only its
containment in J, not equality of the tickets or of their claimants.
-/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q T J R : Finset G} {O A B : I → Finset G}
  {h u g a b x y z : G} {p t m k i j : I} {rank : I → ℕ} {σ τ : Equiv.Perm I}

def Local (O : I → Finset G) (p t : I) (g : G) (P : Finset G) : Prop :=
  ∀ y ∈ P, y ∈ O p ∨ y ∈ O t ∨ y = g

structure Demand (v : I → G → ℝ) (O : I → Finset G) (p t : I) (g : G)
    (P : Finset G) (i : I) : Prop where
  site : Local O p t g P
  size : 2 ≤ P.card
  paid : Early.Guarded v O P
  strict : value v i (O i) < value v i P

namespace Frame
variable (s : Frame v C rank O p t m k h u g)
include s

theorem local_sub (locality : Local O p t g P) : P ⊆ C := by
  intro z hz
  rcases locality z hz with old|old|e
  · exact s.pc old
  · exact s.tc old
  exact e.symm ▸ s.spare.mem

theorem original_demand (site : Local O p t g P) (want : Early.Wanted v O P) :
    ∃ Q ⊆ P, ∃ i, Demand v O p t g Q i := by
  obtain ⟨Q,sub,ne,⟨i,bid⟩,paid⟩ := Early.minimal_ticket s.trial.nn P want
  have size : 2 ≤ Q.card := by
    by_contra! small
    obtain ⟨x,eq⟩ := card_eq_one.mp (show Q.card = 1 by have := card_pos.mpr ne;omega)
    have mem : x ∈ P := sub (by simp [eq])
    exact not_lt_of_ge (s.paid.paid i x (s.local_sub site mem)) (by simpa [eq,value] using bid)
  exact ⟨Q,sub,i,fun y hy => site y (sub hy),size,paid,bid⟩

theorem clash (left : Demand v O p t g P i) (right : Demand v O p t g Q j)
    (pi : Home v O p i) (tj : Home v O t j)
    (sep : (¬ Home v O t i) ∨ (¬ Home v O p j)) (split : Disjoint P Q) : False := by
  have origin (y : G) (hy : y ∈ P ∪ Q) : y ∈ O p ∨ y ∈ O t ∨ ∀ l, y ∉ O l := by
    rcases (mem_union.mp hy).elim (left.site y) (right.site y) with yp|yt|e
    · exact .inl yp
    · exact .inr (.inl yt)
    exact .inr (.inr (e.symm ▸ s.spare.free))
  rcases sep with ti|pj
  · exact s.trial.no_dual (by simp) (by simp) (distinct s.paid).1
      (s.local_sub left.site) (s.local_sub right.site) left.size right.size split origin
      left.paid right.paid pi tj ti left.strict right.strict.le
  apply s.trial.no_dual (by simp) (by simp) (distinct s.paid).1.symm
    (s.local_sub right.site) (s.local_sub left.site) right.size left.size split.symm _
    right.paid left.paid tj pi pj right.strict left.strict.le
  intro y hy
  rw [or_left_comm]
  exact origin y (by rwa [union_comm])

theorem exclusive_t (right : Demand v O p t g Q j) (out : ¬ Home v O p j)
    (left : Demand v O p t g P i) (split : Disjoint P Q) :
    ¬ Home v O p i := fun pi =>
  s.clash left right pi ((s.roots j).resolve_left out) (.inr out) split

theorem exclusive_p (left : Demand v O p t g P i) (out : ¬ Home v O t i)
    (right : Demand v O p t g Q j) (split : Disjoint P Q) :
    ¬ Home v O t j := fun tj =>
  s.clash left right ((s.roots i).resolve_right out) tj (.inl out) split

theorem paid_between (left : Demand v O p t g P i) (out : ¬ Home v O t i)
    (right : Demand v O p t g Q j) (off : ¬ Home v O p j)
    (site : Local O p t g T) (lp : Disjoint P T) (rq : Disjoint Q T) : Whole v O T := by
  intro r
  apply le_of_not_gt
  intro bid
  obtain ⟨R,sub,w,want⟩ := s.original_demand site ⟨r,bid⟩
  exact (s.roots w).elim (s.exclusive_t right off want (rq.mono_right sub).symm)
    (s.exclusive_p left out want (lp.mono_right sub))

theorem paid_spare (right : Demand v O p t g Q j) (off : ¬ Home v O p j)
    (inside : T ⊆ insert g (O t)) (rq : Disjoint Q T) : Whole v O T := by
  have site : Local O p t g T := fun y hy => .inr ((mem_insert.mp (inside hy)).symm)
  intro r
  apply le_of_not_gt
  intro bid
  obtain ⟨R,sub,w,want⟩ := s.original_demand site ⟨r,bid⟩
  have tw := (s.roots w).resolve_left (s.exclusive_t right off want (rq.mono_right sub).symm)
  exact not_lt_of_ge (s.trial.no_local (by simp) s.spare.mem s.spare.free
    (sub.trans inside) want.size want.paid tw) want.strict

theorem arm_demand (ha : a ∈ O p) (bid : value v i (O i) < value v i {a,g}) :
    Demand v O p t g {a,g} i ∧ ¬ Home v O p i := by
  refine ⟨⟨?_,(card_pair (s.ag ha)).ge,s.pair_guarded (s.pc ha) s.spare.mem,bid⟩,
    fun pi => (s.arm_paid ha i pi).not_gt bid⟩
  intro y hy
  rcases mem_insert.mp hy with e|e
  · exact .inl (e.symm ▸ ha)
  exact .inr (.inr (mem_singleton.mp e))

theorem conflict_demand (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g}) :
    Demand v O p t g {x,g} i ∧ ¬ Home v O t i := by
  refine ⟨⟨?_,(card_pair (s.xg hx)).ge,s.pair_guarded (s.tc hx) s.spare.mem,bid⟩,
    (s.pair_location hx bid).2.1⟩
  intro y hy
  apply Or.inr
  rcases mem_insert.mp hy with e|e
  · exact .inl (e.symm ▸ hx)
  exact .inr (mem_singleton.mp e)

end Frame
#print axioms Frame.paid_between
end EFXNPlusFive.CommonHigh
