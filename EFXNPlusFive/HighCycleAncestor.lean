import EFXNPlusFive.HighCycleCone
import EFXNPlusFive.HighStationary
import EFXNPlusFive.SingleArena

/-! Release of an old bare label along a path to a residual triple.
In the two-single case the two transversal triples are paid everywhere. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet
set_option linter.unusedSectionVars false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t a w : I} {B : I → Finset G}
  {h c d u b x y f z g l m q : G} {T R P Q Y : Finset G} {p : I → ℕ}

open Single

namespace BroadFrame
variable (s : BroadFrame v C h ρ B c d p i k j u b x y f z)
include s

set_option maxHeartbeats 600000 in
/-- A former bare label at the start of a suffix to a triple, disjoint
from the two actual avoiding paths, costs strictly less than h at the
reserve. The original predecessor may fall below W but pays every head. -/
theorem ancestor (dt : Debt v C ρ B h x y b z l T)
    (rn : r ≠ ρ) (br : B r = {q}) (qc : q ∉ C)
    (rt : Walk (Edge v ρ B) r t) (win : value v t (B t) ≤ value v t T)
    (av : PhysicalOffer v C h ρ B c k j f a) (au : PhysicalOffer v C h ρ B d j i u w)
    (sv : Separated (Edge v ρ B) r t k a) (su : Separated (Edge v ρ B) r t j w) :
    v ρ q < v ρ h := by
  by_contra! dear
  let F (n : I) := if n = ρ ∨ n = i then v n h else value v n (B n)
  have floor (n : I) (g : G) (gc : g ∈ C) : v n g ≤ F n := by
    dsimp [F]
    split
    · rename_i hn
      rcases hn with rfl|rfl
      · exact s.deck.peak.2 _ gc
      · exact s.highI.2 _ gc
    · exact s.deck.paid _ _ gc
  have paid (n : I) : F n ≤ value v n (B n) := by
    dsimp [F]
    split
    · exact s.deck.paid _ _ s.deck.peak.1
    · exact le_rfl
  have cap : Safe v F T := by
    intro n g gt
    by_cases hn : n = ρ ∨ n = i
    · rw [show F n = _ from ite_eq_left hn]
      rcases hn with rfl|rfl
      · exact dt.cap _ gt
      · exact (v_mono v s.nn _ (erase_subset _ _)).trans (s.low_debt dt).le
    rw [show F n = _ from ite_eq_right hn]
    exact dt.paid _ (fun e => hn (Or.inl e)) _ gt
  have miss (n : I) (ns : PairSource v ρ B n) : r ≠ n := by
    intro eq
    have h₂ := ns.2.2
    rw [← eq,br,card_singleton] at h₂
    contradiction
  apply s.no
  refine s.deck.fill3_stationary_floor s.nn s.clear rn s.knr s.jnr s.inr
    (miss _ s.srcK) (miss _ s.srcJ) s.kj (miss _ s.srcI) s.ik.symm s.ij.symm
    (walk_away rt rn) av.tn au.tn s.srcI.2.1 rt av.path au.path
    sv su (Or.inr (au.avoids s.srcK s.kj)) F floor (fun n _ _ => paid n)
    (show F ρ ≤ value v ρ {q} by simpa [F] using dear)
    ((paid _).trans win) ((paid _).trans av.req.2.le) ((paid _).trans au.req.2.le)
    (show F i ≤ value v i {h,l} by simpa [F] using
      (in_packet s.nn i (show h ∈ ({h,l} : Finset G) by simp))) ?_
    (safe_packet_floor s.nn s.deck.peak.1 floor (Or.inl ⟨q,qc,rfl⟩))
    cap (safe_packet_floor s.nn s.deck.peak.1 floor (pair_pkt s.fC s.deck.pc s.fc))
    (safe_packet_floor s.nn s.deck.peak.1 floor (pair_pkt s.uC s.deck.pd s.ud))
    (safe_packet_floor s.nn s.deck.peak.1 floor (pair_pkt s.deck.peak.1 dt.active dt.away.symm))
  intro g
  rw [br,mark_one,s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,
    mark_two s.fc,mark_two s.ud,mark_two dt.away.symm]
  have := dt.stock g
  omega

theorem no_bare (dt : Debt v C ρ B h x y b z l T)
    (rn : r ≠ ρ) (rs : Source v ρ B r) (br : B r = {q}) (qc : q ∉ C)
    (rt : Walk (Edge v ρ B) r t) (win : value v t (B t) ≤ value v t T) : False := by
  obtain ⟨_,av⟩ := s.V
  obtain ⟨_,au⟩ := s.U
  have miss (n : I) (ns : PairSource v ρ B n) : r ≠ n := by
    intro eq
    have h₂ := ns.2.2
    rw [← eq,br,card_singleton] at h₂
    contradiction
  have less := s.ancestor dt rn br qc rt win av au
    (Or.inr (fun rr => miss _ s.srcK (av.only _ rn rs rr)))
    (Or.inr (fun rr => miss _ s.srcJ (au.only _ rn rs rr)))
  exact less.not_ge ((in_packet s.nn _ (by simp)).trans
    (s.deck.expensive s.nn s.clear s.no rn rs br).le)

theorem origins (dt : Debt v C ρ B h x y b z l T)
    (tn : t ≠ ρ) (win : value v t (B t) ≤ value v t T) :
    Walk (Edge v ρ B) k t ∨ Walk (Edge v ρ B) j t := by
  obtain ⟨r,rn,rs,rt⟩ := ordinary_origin s.clear tn
  rcases s.deck.form r rn with ⟨q,qc,br⟩|pr
  · exact (s.no_bare dt rn rs br qc rt win).elim
  rcases s.roots (show PairSource v ρ B r from ⟨rn,rs,pr.1⟩) with rfl|rfl|rfl
  · exact ((s.cone dt rt).not_ge ((s.deck.paid _ _ s.deck.peak.1).trans win)).elim
  · exact Or.inl rt
  · exact Or.inr rt

theorem global_N (si : Sole v ρ B c d i) (sj : Sole v ρ B c d j)
    (tn : t ≠ ρ) : value v t {y,b,z} < value v t (B t) := by
  by_contra! win
  have gt := (s.deck.paid t h s.deck.peak.1).trans win
  rcases s.origins s.debtN tn win with kt | jt
  · exact (s.k_N si sj kt).not_ge gt
  · exact (s.j_N si sj jt).not_ge gt

theorem arena (si : Sole v ρ B c d i) (sj : Sole v ρ B c d j) :
    Arena v C ρ B h c d p i k j u b x y f z := by
  obtain ⟨u',ou⟩ := si
  obtain ⟨f',of'⟩ := sj
  obtain ⟨_,au⟩ := s.U
  obtain ⟨_,af⟩ := s.V
  have eu := ou _ _ au.tn (Or.inr au.req)
  have ef := of' _ _ af.tn (Or.inl af.req)
  subst u'; subst f'
  have si : Sole v ρ B c d i := ⟨_,ou⟩
  have sj : Sole v ρ B c d j := ⟨_,of'⟩
  exact ⟨s.deck,s.opt,s.pr,s.nn,s.no,s.hc,s.gen,s.tri,s.ik,s.ij,s.kj,s.Xi,s.Xk,s.Xj,
    s.highI,s.highJ,Or.inl s.highK,ou,of',s.safeB,s.safeZ,s.safeBY,s.safeBZ,s.safeYZ,
    s.guard.le,s.U_reserve,s.reserve s.debtN,
    fun _ path => (s.global_N si sj (walk_away path s.jnr)).le,
    fun _ path => (s.global_N si sj (walk_away path s.knr)).le,
    Or.inl (fun _ tn => (s.swap.global_N si sj tn).le),Or.inl s.highK⟩

end BroadFrame
end EFXNPlusFive.Homogeneous.ProtectedStop
