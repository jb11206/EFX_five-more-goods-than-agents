import EFXNPlusFive.CommonRivals
import EFXNPlusFive.CommonTOnlyDemand

/-! [1236] §1. The actual cross-arm placement suffices even for a three-good disputed head. The retained pair may travel intact. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

variable {ρ : Equiv.Perm I} {l : I} {f n : G} {M K T : Finset G}

namespace Deposit
variable (D : Deposit v C rank O p t m h u g a b k z w A σ)
include D

theorem cross_guard (initial : Wants v O t {a,g})
    (sub : J ⊆ insert b (Alt O t g z)) (size : 2 ≤ J.card) (guard : Early.Guarded v O J) :
    HomeGuard v O t J := by
  obtain ⟨B,τ,E,_,_⟩ := D.cross_arm D.zt D.pp D.ce initial D.pose D.triggered
  have patch := (D.side_parts D.zt D.pp D.ce).into
    (card_pair (D.distinct_pt D.cp D.zt)).ge size D.setup.two.ge sub
  intro l tl
  rw [← E.home l tl]
  exact E.forbid_home_current D.trial.toSelected patch
    (guard_up (D.pair_guarded (D.pc D.cp) (D.tc D.zt)) E.rise)
    (guard_up guard E.rise) (D.setup.guard_m E.rise) l tl

theorem p_shut (cp : c ∈ O p) (pi : Home v O p i) : value v i {c,g} ≤ value v i (O i) := by
  have cg : c ≠ g := fun e => D.toTwoLow.spare.free p (e ▸ cp)
  have sub : ({c,g} : Finset G) ⊆ insert g (O p) :=
    insert_subset (mem_insert_of_mem cp) (singleton_subset_iff.mpr (mem_insert_self _ _))
  exact D.trial.no_local (by simp) D.toTwoLow.spare.mem D.toTwoLow.spare.free sub
    (card_pair cg).ge (D.pair_guarded (D.pc cp) D.toTwoLow.spare.mem) pi

theorem b_bank (initial : Wants v O t {a,g}) (hx : x ∈ insert g (O t)) : Whole v O {b,x} := by
  by_cases xz : x = z
  · subst x
    exact D.opposite_arm D.zt D.cp D.ep D.ce initial D.pose
  intro l
  by_cases tl : Home v O t l
  · have sub : x ∈ Alt O t g z := by simpa [Alt,xz] using hx
    have xc := (D.side_parts D.zt D.pp D.ce).core_middle (mem_insert_of_mem sub)
    have bx : b ≠ x := by
      rcases mem_insert.mp hx with eq|xt
      · exact fun eq' => D.toTwoLow.spare.free p ((eq'.trans eq) ▸ D.ep)
      exact D.distinct_pt D.ep xt
    exact D.cross_guard initial (insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.mpr (mem_insert_of_mem sub))) (card_pair bx).ge
      (D.pair_guarded (D.pc D.ep) xc) l tl
  rcases mem_insert.mp hx with eq|xt
  · rw [eq];exact D.p_shut D.ep (D.origin tl)
  obtain ⟨j,tj,bid⟩ := initial
  exact le_of_not_gt fun req =>
    D.trial.no_crossed_arms (by simp) (by simp) (distinct D.paid).1 D.ep D.cp D.ce.symm xt
      D.toTwoLow.spare.mem (Or.inr D.toTwoLow.spare.free) (D.distinct_tg xt)
      (D.origin tl) tj tl req bid.le

theorem f_pair (initial : Wants v O t {a,g})
    (hx : x ∈ insert b (insert g (O t))) (hy : y ∈ insert b (insert g (O t))) :
    Whole v O {x,y} := by
  rcases mem_insert.mp hx with eq|xt
  · rw [eq]
    rcases mem_insert.mp hy with ey|yt
    · rw [ey,insert_eq_of_mem (mem_singleton_self _)]
      intro l;simpa only [value,sum_singleton] using D.paid.paid l b (D.pc D.ep)
    exact D.b_bank initial yt
  rcases mem_insert.mp hy with eq|yt
  · rw [eq,pair_comm];exact D.b_bank initial xt
  intro l
  rcases mem_insert.mp xt with eq|xt
  · rw [eq]
    rcases mem_insert.mp yt with ey|yt
    · rw [ey,insert_eq_of_mem (mem_singleton_self _)]
      simpa only [value,sum_singleton] using D.paid.paid l g D.toTwoLow.spare.mem
    rw [pair_comm];exact D.paid_g l y yt
  rcases mem_insert.mp yt with eq|yt
  · rw [eq];exact D.paid_g l x xt
  exact (mono_value D.trial.nn l (insert_subset xt (singleton_subset_iff.mpr yt))).trans (D.tsource l)

theorem f_guard (initial : Wants v O t {a,g})
    (sub : J ⊆ insert b (insert g (O t))) (size : J.card = 3) :
    Early.Guarded v O J := by
  intro l x hx
  obtain ⟨y,r,_,eq⟩ := card_eq_two.mp (show (J.erase x).card = 2 by rw [card_erase_of_mem hx,size])
  have pair := (erase_subset x J).trans sub
  rw [eq] at pair ⊢
  exact D.f_pair initial (pair (by simp)) (pair (by simp)) l

theorem head_count (hx : x ∈ insert b (Alt O t g z)) :
    ((insert b (Alt O t g z)).erase x).card = 3 := by
  have bt : b ∉ O t := fun own => (distinct D.paid).1 (D.paid.unique _ _ _ D.ep own)
  have bg : b ≠ g := fun e => D.toTwoLow.spare.free p (e ▸ D.ep)
  rw [card_erase_of_mem hx,card_insert_of_notMem (by simp [Alt,bt,bg]),D.alt_three D.zt]

theorem home_heads (initial : Wants v O t {a,g}) (i : I) (ti : Home v O t i) :
    Heads v i (insert b (Alt O t g z)) (value v i (O i)) := by
  intro x hx
  have sub := (erase_subset x (insert b (Alt O t g z))).trans
    (insert_subset_insert b (insert_subset_insert g (erase_subset z (O t))))
  exact D.cross_guard initial (erase_subset ..) (by rw [D.head_count hx];decide)
    (D.f_guard initial sub (D.head_count hx)) i ti

theorem nong (initial : Wants v O t {a,g}) : Whole v O (insert b ((O t).erase z)) := by
  have bt : b ∉ (O t).erase z := fun own =>
    (distinct D.paid).1 (D.paid.unique _ _ _ D.ep (mem_of_mem_erase own))
  have sz : (insert b ((O t).erase z)).card = 3 := by
    rw [card_insert_of_notMem bt,card_erase_of_mem D.zt,D.triple]
  have sub := insert_subset_insert b (erase_subset z (O t))
  have guard := D.f_guard initial (sub.trans (insert_subset_insert b (subset_insert ..))) sz
  intro l
  by_cases tl : Home v O t l
  · exact D.cross_guard initial (insert_subset_insert b (subset_insert ..)) (by rw [sz];decide) guard l tl
  obtain ⟨j,tj,bid⟩ := initial
  have jz : TOnly v O p t m j :=
    ⟨tj,fun pj => (D.p_shut D.cp pj).not_gt bid,fun mj => (D.m_cone_g_pair (D.pc D.cp) mj).not_gt bid⟩
  exact le_of_not_gt fun req => D.exterior_head_no_p D.cp D.ep D.ce jz bid sub
    (by rw [sz];decide) guard req (D.origin tl)

end Deposit
#print axioms Deposit.home_heads
#print axioms Deposit.nong
#print axioms Deposit.f_pair
end
end EFXNPlusFive.CommonTopMenu
