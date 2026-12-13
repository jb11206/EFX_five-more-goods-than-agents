import EFXNPlusFive.CommonReversePrices

/-!
# Upgrade the winning Y ticket and make the actual t shift [1466]

Y is the exterior of the t cone minus p and m. The buyer of D gets
the actual three labels of D, and the old X ticket is replaced by M in
the winning assignment. The two centre slots are w and A. Nothing is
yet claimed about the prices of A's heads.
-/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk Clear Route)
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {B Q : I → Finset G}
  {rank : I → ℕ} {h u g c e x w : G} {p t m i j : I} {σ : Equiv.Perm I}

def Zone (v : I → G → ℝ) (B : I → Finset G) (p t m i : I) : Prop :=
  ¬ Walk (Arc v B) t i ∧ i ≠ p ∧ i ≠ m

def Piece (v : I → G → ℝ) (B : I → Finset G) (t m : I) (U : Finset G) : Prop :=
  U = B m ∨ ∃ j z, ¬ Walk (Arc v B) t j ∧ U = B j ∧ B j = {z}

structure Stage (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (B : I → Finset G) (p t m : I) (h u g c e : G) (σ : Equiv.Perm I)
    (w x : G) (Q : I → Finset G) : Prop extends Dispute v C rank B p t m h u g c e σ w x where
  frame : Frame v C (insert x (B p)) (alt (B t) x g) h w Q p m
  floor : ∀ i, i ≠ p → i ≠ m → value v i (B i) ≤ value v i (Q i)
  pieces : ∀ i, Zone v B p t m i → Piece v B t m (Q i)

omit [Fintype G] [DecidableEq G] in
/-- Acyclicity only on the named side, fixing every exterior slot and
preserving every current receipt. -/
theorem settle_side (v : I → G → ℝ) (Q : I → Finset G) (Y : I → Prop) :
    ∃ τ : Equiv.Perm I, (∀ i, ¬ Y i → τ i = i) ∧
      (∀ i, value v i (Q i) ≤ value v i (Q (τ i))) ∧
      Clear (OnSide Y (Arc v (fun i => Q (τ i)))) := by
  classical
  let family := univ.filter (fun τ : Equiv.Perm I =>
    (∀ i, ¬ Y i → τ i = i) ∧ ∀ i, value v i (Q i) ≤ value v i (Q (τ i)))
  have start : Equiv.refl I ∈ family :=
    mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl,fun _ => le_rfl⟩
  obtain ⟨τ,ht,best⟩ := exists_max_image family (fun τ => ∑ i, value v i (Q (τ i))) ⟨_,start⟩
  obtain ⟨fix,gain⟩ := (mem_filter.mp ht).2
  refine ⟨τ,fix,gain,?_⟩
  apply Quartet.clear_of_no_rotation
  intro ρ step strict
  have better (i : I) : value v i (Q (τ i)) ≤ value v i (Q (τ (ρ i))) := by
    rcases step i with same|edge
    · rw [same]
    exact le_of_lt edge.2.2
  have legal : ρ.trans τ ∈ family := by
    refine mem_filter.mpr ⟨mem_univ _,?_,fun i => (gain i).trans (better i)⟩
    intro i out
    have pin := (step i).resolve_right (fun e' => out e'.1)
    exact (congrArg τ pin).trans (fix i out)
  apply (best _ legal).not_gt
  obtain ⟨i,hi⟩ := strict
  exact sum_lt_sum (fun l _ => better l) ⟨i,mem_univ _,hi.2.2⟩

namespace Dispute
variable (s : Dispute v C rank B p t m h u g c e σ w x)
include s

theorem upgrade (hi : Zone v B p t m i) :
    let U := board B p t m (B m) (alt (B t) x g) (insert x (B p)) (σ i)
    Piece v B t m U ∧ value v i (hold B p c u σ i) ≤ value v i U := by
  have nt : ¬ Walk (Arc v B) t (σ i) := by
    intro path
    have fix := s.chosen.fixed (σ i) (fun h' => h'.1 path)
    exact hi.1 ((σ.injective fix) ▸ path)
  have it : σ i ≠ t := fun e' => nt (by rw [e'])
  have im : σ i ≠ m := fun e' => hi.2.2 (σ.injective (e'.trans s.fix_m.symm))
  by_cases ip : σ i = p
  · simp only [board,ite_eq_left ip,hold,seated_at ip]
    refine ⟨.inl rfl,?_⟩
    rw [s.topPair]
    exact major_pair s.trial.nn s.hu (s.highest.best _ _ (s.active s.carried))
  obtain ⟨z,_,hz⟩ := s.paid.bare (σ i) (by simp [ip,it,im])
  simp only [board,ite_eq_right ip,ite_eq_right it,ite_eq_right im,hold,seated_off ip]
  exact ⟨.inr ⟨σ i,z,nt,rfl,hz⟩,le_rfl⟩

theorem build : ∃ Q, Stage v C rank B p t m h u g c e σ w x Q := by
  obtain ⟨k,tk,bid⟩ := s.strict
  obtain ⟨ρ,hρ⟩ := Quartet.route s.trial.clear tk
  let W := board B p t m (B m) (alt (B t) x g) (insert x (B p))
  let Q := fun i => W (σ (ρ i))
  have bare (i : I) (ip : i ≠ p) (it : i ≠ t) (im : i ≠ m) :
      W i = B i := by simp [W,board,ip,it,im]
  have stay (i : I) (nt : ¬ Walk (Arc v B) t i) : ρ i = i := by
    by_contra moved
    exact nt (hρ.along i moved).1
  have zone (i : I) (hi : Zone v B p t m i) : Piece v B t m (Q i) ∧
      value v i (hold B p c u σ i) ≤ value v i (Q i) := by
    rw [show Q i = W (σ i) by simp [Q,stay i hi.1]]
    exact s.upgrade hi
  have interior (i : I) (ti : Walk (Arc v B) t i) :
      value v i (B i) ≤ value v i (Q i) := by
    by_cases ik : i = k
    · subst i
      have pt := (CommonTopMenu.distinct s.paid).1
      simpa only [Q,hρ.endslot,s.fix_t,W,board,ite_eq_right pt.symm,ite_eq_left rfl,ite_true] using
        (show value v k (B k) ≤ value v k (alt (B t) x g) from bid.le)
    have it : ρ i ≠ t := fun e' => ik (ρ.injective (e'.trans hρ.endslot.symm))
    have reach : Walk (Arc v B) t (ρ i) := by
      by_cases move : ρ i = i
      · rwa [move]
      exact (hρ.along _ (fun e' => move (ρ.injective e'))).1
    have holdσ := s.chosen.fixed (ρ i) (fun h' => h'.1 reach)
    have ip : ρ i ≠ p := fun e' => s.root.1 (e' ▸ reach)
    have im : ρ i ≠ m := fun e' => s.separation (e' ▸ reach)
    rw [show Q i = B (ρ i) by simp only [Q,holdσ,bare _ ip it im]]
    rcases hρ.loose i ik with same|edge
    · rw [same]
    exact le_of_lt edge
  have floor (i : I) (ip : i ≠ p) (im : i ≠ m) : value v i (B i) ≤ value v i (Q i) := by
    by_cases ti : Walk (Arc v B) t i
    · exact interior i ti
    exact (s.chosen.gain i).trans (zone i ⟨ti,ip,im⟩).2
  obtain ⟨pt,pm,tm⟩ := CommonTopMenu.distinct s.paid
  have full : Realised Q := (show Realised W from board_real s.paid s.parts_D).perm (ρ.trans σ)
  have qm : Q m = insert x (B p) := by
    simp [Q,stay m s.separation,s.fix_m,W,board,pm.symm,tm.symm]
  have qp : Q p = {w} := by
    have ht := (s.chosen.stays p s.root).not_t
    have hm := (s.chosen.stays p s.root).not_m
    simpa only [Q,stay p s.root.1,bare _ s.nontrivial ht hm] using s.oldFirst
  have light (i : I) (im : i ≠ m) : Light C (alt (B t) x g) (Q i) := by
    have off : σ (ρ i) ≠ m := fun e' => im (ρ.injective
      ((σ.injective (e'.trans s.fix_m.symm)).trans (stay m s.separation).symm))
    by_cases ip : σ (ρ i) = p
    · rw [show Q i = B m by simp [Q,W,board,ip]]
      exact .inr (.inl ⟨by rw [s.topPair,card_pair s.hu],(s.paid.active m (by simp)).2⟩)
    by_cases it : σ (ρ i) = t
    · exact .inl (by simp [Q,W,board,it,pt.symm])
    obtain ⟨z,_,eq⟩ := s.paid.bare (σ (ρ i)) (by simp [ip,it,off])
    exact .inr (.inr ⟨z,(bare _ ip it off).trans eq⟩)
  have bank (i : I) (ip : i ≠ p) (im : i ≠ m) :
      Covers v h (alt (B t) x g) i (value v i (Q i)) ∧ v i w ≤ value v i (Q i) := by
    refine ⟨?_,(s.protectedRow i ip).trans (floor i ip im)⟩
    by_cases ti : Walk (Arc v B) t i
    · exact (s.at_t_side ti).mono (interior i ti)
    exact (s.at_exterior ti).mono (zone i ⟨ti,ip,im⟩).2
  have tray : Tray v C (insert x (B p)) (alt (B t) x g) h Q m :=
    ⟨s.trial.nn,s.highest,full,qm,s.size,insert_subset s.xt (s.paid.active p (by simp)).2,light⟩
  exact ⟨Q,s,⟨tray,pm,qp,s.at_p.mono s.raised.le,s.at_private,bank,s.trial.no⟩,
    floor,fun i hi => (zone i hi).1⟩

end Dispute

namespace Stage
variable (a : Stage v C rank B p t m h u g c e σ w x Q)
include a

theorem settle : ∃ U, Stage v C rank B p t m h u g c e σ w x U ∧
    Clear (OnSide (Zone v B p t m) (Arc v U)) := by
  obtain ⟨τ,fix,gain,clr⟩ := settle_side v Q (Zone v B p t m)
  have tp : τ p = p := fix _ (fun f => f.2.1 rfl)
  have tm : τ m = m := fix _ (fun f => f.2.2 rfl)
  let U := fun i => Q (τ i)
  have physical : Tray v C (insert x (B p)) (alt (B t) x g) h U m :=
    ⟨a.trial.nn,a.highest,a.frame.full.perm τ,by simpa only [U,tm] using a.frame.whole,
      a.size,a.frame.inside,fun i im => a.frame.light _ (fun e' => im
        (τ.injective (e'.trans tm.symm)))⟩
  refine ⟨U,⟨a.toDispute,⟨physical,a.frame.pm,by simpa only [U,tp] using a.frame.priv,
    a.frame.atP,a.frame.atM,?_,a.trial.no⟩,?_,?_⟩,clr⟩
  · intro i ip im
    obtain ⟨h',h''⟩ := a.frame.outside i ip im
    exact ⟨h'.mono (gain i),h''.trans (gain i)⟩
  · exact fun i ip im => (a.floor i ip im).trans (gain i)
  intro i hi
  apply a.pieces
  by_contra no
  exact no ((τ.injective (fix _ no)).symm ▸ hi)

end Stage

#print axioms Dispute.build
#print axioms Stage.settle
end EFXNPlusFive.CommonOutside
