import EFXNPlusFive.CommonWeave

/-! [1457]/[1467] reverse threshold with the actual mixed placement.
The t cone need not contain m. Neither old payment of J nor payment
of the other arm at original prices is assumed. -/
namespace EFXNPlusFive
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach CommonHigh
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C J : Finset G} {O A B : I → Finset G}
  {h u g a b x y z : G} {p t m k i j r : I} {rank : I → ℕ} {μ τ : Equiv.Perm I}

namespace CommonHigh

theorem Supply.impossible (s : Supply v C rank O p t m k h u g a b J B τ r z A)
    (mixed : Mixing v O p m a u μ) : False := by
  obtain ⟨x,xt,xj⟩ := not_subset.mp s.sub.2
  obtain ⟨F,j,stock,gain,exterior⟩ := s.weave mixed xt xj
  have cap (i : I) := (s.setup.cap i).trans (s.before.rise i)
  refine s.reprice stock ?_ cap s.paid ?_ ?_
  · intro i im
    have high := (cap i).trans (gain i im)
    have pure := (s.prior_label.2.2 i).trans (gain i im)
    refine ⟨high,fun y hy => (s.paid i y hy).trans (gain i im),?_⟩
    rw [stock.start]
    exact pair_heads s.trial.nn pure ((s.highest.best i x stock.xc).trans high)
  · intro i loc outside
    rcases loc with im|away
    · have nt := (s.setup.source_pure s.before s.source s.width s.held).1
      exact s.owners s.source.1 nt s.prior_label.2.1 (by simp [im,stock.start])
    rcases exterior i away with ij|hg|⟨q,_,_,both⟩
    · exact (outside (by rw [ij,stock.ticket];exact stock.inside)).elim
    · exact (outside (by rw [hg];exact s.mixed.core_right)).elim
    exact both
  intro i away core ij
  rcases (exterior i away).resolve_left ij with hg|⟨q,eq,qc,_⟩
  · simp [hg]
  exact (qc (core (by simp [eq]))).elim

theorem Frame.impossible (s : Frame v C rank O p t m k h u g)
    (arms : O p = {a,b}) (mixed : Mixing v O p m a u μ) : False := by
  obtain ⟨_,_,_,_,_,_,sp⟩ := s.supply arms
  exact sp.impossible mixed

end CommonHigh

namespace CommonTopMenu
theorem TwoLow.reverse_low (s : TwoLow v C rank O p t m h u g)
    (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (ha : a ∈ O p) (mixed : value v j (O j) < value v j {a,u})
    (out : ¬ Home v O t j) :
    ∀ k, Home v O p k → value v k (O t) < v k h := by
  obtain ⟨_,nm,origin⟩ := s.mixed_buyer ha mixed
  have path := origin.resolve_right out
  have edge : Arrow v O j m := by
    unfold Arrow
    rw [s.topPair]
    exact mixed.trans_le (major_pair s.trial.nn s.hu
      (s.highest.best j a ((s.paid.active p (by simp)).2 ha)))
  have inside : Home v O p m := path.tail edge
  obtain ⟨b,hb⟩ := card_eq_one.mp (show ((O p).erase a).card = 1 by
    rw [card_erase_of_mem ha,s.pair])
  have arms : O p = {a,b} := by rw [← hb,insert_erase ha]
  intro k hk
  apply lt_of_not_ge
  intro high
  have frame : Frame v C rank O p t m k h u g := ⟨s,inside,hk,high,.inl ⟨x,hx,i,bid⟩⟩
  let X (l : I) := Home v O p l ∧ l ≠ m
  have side (l : I) (lj : Quartet.Walk (Arc v O) l j) : X l :=
    ⟨(frame.roots l).resolve_right (fun tl => out (tl.trans lj)),
      fun lm => nm (lm ▸ lj)⟩
  obtain ⟨μ,mount⟩ := mount_of_path (D:=fun _ => True) s.trial.clear trivial path side mixed
  apply frame.impossible arms (μ:=μ)
  refine ⟨?_,mount.gain⟩
  intro l hl
  apply mount.fixed
  intro h'
  exact hl.elim h'.2 (fun n => n h'.1)

#print axioms TwoLow.reverse_low
end CommonTopMenu
end EFXNPlusFive
