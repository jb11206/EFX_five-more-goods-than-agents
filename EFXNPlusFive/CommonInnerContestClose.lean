import EFXNPlusFive.CommonInnerContest
import EFXNPlusFive.CommonReverseStage

/-! Exclude a real right objection using the shared two-centre tray.
The only source that the shared tray needs to price is an actual old
bare label: active supply is ruled out at the original joint selector.
This avoids importing the outside-m premise from [1466]. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O B : I → Finset G} {C : Finset G}
  {p t m i : I} {rank : I → ℕ} {h u g z w : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem inside_no_objection (pose : Pose v O p t m (O m) (O m) B σ)
    (hm : Home v O t m) (bare : B p = {z}) (zC : z ∉ C)
    (hw : w ∈ O t) (hi : Home v O t i)
    (want : value v i (O i) < value v i (insert g ((O t).erase w)))
    (high : ∀ j, ¬ Home v O t j → value v j {h,g} ≤ value v j (B j))
    (mp : Home v O p m) (low : ∀ k, Home v O p k → value v k (O t) ≤ v k h)
    (priv : ∀ j, j ≠ p → v j z ≤ value v j (O j))
    (big : value v m {h,g} ≤ v m z) : False := by
  classical
  let S := insert w (O p)
  let D := insert g ((O t).erase w)
  let X := Zone v O p t m
  obtain ⟨G,frame,left,gain⟩ := s.inside_contest pose hm bare zC hw hi want high mp low priv big
  have prior : Covers v h D p (value v p (O p)) :=
    ⟨s.paid.paid p h s.highest.label,s.alt_heads_p hw⟩
  have wp : w ∉ O p := fun wP => (distinct s.paid).1 (s.paid.unique p t w wP hw)
  have bills : ∀ k, Home v O t k → ∀ c ∈ O p, value v k {c,w} ≤ value v k (O k) :=
    (s.home_alternate_objection hw hi want mp low).2.2
  have clr : Clear (OnSide X (Arc v G)) := by
    intro U nonempty
    obtain ⟨r,hr,no⟩ := pose.clear U nonempty
    refine ⟨r,hr,?_⟩
    intro j hj ed
    apply no j hj
    have er := left r ed.2.1.1 ed.2.1.2.1
    have ej := left j ed.1.1 ed.1.2.1
    have price := ed.2.2
    change value v j (G j) < value v j (G r) at price
    rw [er,ej] at price
    exact ⟨ed.1.1,ed.2.1.1,price⟩
  have xHeads (j : I) (hj : X j) : Heads v j S (value v j (G j)) := by
    intro b hb
    apply le_of_not_gt
    intro claim
    obtain ⟨r,src,path⟩ := Quartet.source_path clr j
    have hr := OnSide.backward path hj
    have boardRoute : Walk (Away v O t B) r j := by
      apply Relation.ReflTransGen.mono
        (show OnSide X (Arc v G) ≤ Away v O t B from ?_) _ _ path
      intro a b e
      have sold := e.2.2
      change value v a (G a) < value v a (G b) at sold
      rw [left a e.1.1 e.1.2.1,left b e.2.1.1 e.2.1.2.1] at sold
      exact ⟨e.1.1,e.2.1.1,sold⟩
    have nr : σ r ≠ p := by
      intro rp
      apply s.inside_active_block pose hm hw hb hi want high low boardRoute hj.1 rp
      rwa [← left j hj.1 hj.2.1]
    have nm : σ r ≠ m := fun e => pose.frozen.out hr.1 (e.symm ▸ hm)
    obtain ⟨q,qc,rb⟩ := pose.aside_mem s.paid hr.1 nr nm
    have rBare : G r = {q} := (left r hr.1 hr.2.1).trans rb
    have rOriginal : O (σ r) = {q} := (pose.aside nr nm).symm.trans rb
    have qGuard (k : I) (kp : k ≠ p) (km : k ≠ m) : v k q ≤ value v k (G k) := by
      by_cases kH : Home v O t k
      · have h : value v k (O (σ r)) ≤ value v k (O k) := by
          apply le_of_not_gt
          intro edge
          exact (pose.frozen.out hr.1) (kH.tail edge)
        simpa only [rOriginal,value,sum_singleton] using h.trans (gain k ⟨kp,km⟩)
      exact le_of_not_gt (fun gt => src k ⟨⟨kH,kp,km⟩,hr,by
        change value v k (G k) < value v k (G r)
        simpa only [rBare,value,sum_singleton] using gt⟩)
    obtain ⟨ρ,rpath⟩ := route clr path
    have fixedP : ρ p = p := by
      by_contra moved
      exact (OnSide.forward (rpath.along _ moved).1 hr).2.1 rfl
    have fixedM : ρ m = m := by
      by_contra moved
      exact (OnSide.forward (rpath.along _ moved).1 hr).2.2 rfl
    obtain ⟨τ,fired⟩ := fired_of_route (v:=v) (Q:=G) (b:=b) rpath
      (fun _ _ edge => edge.2.2) fixedP fixedM hr.2.1 frame.pm
      (by rw [frame.whole]; exact claim.le)
    have atP : Covers v h D p (value v p (S.erase w)) := by
      change Covers v h D p (value v p ((insert w (O p)).erase w))
      rw [erase_insert wp]
      exact prior
    exact frame.source_return hb (mem_insert_self w (O p)) hr.2.2 hr.2.1 fired
      (.inr ⟨q,rBare,qGuard⟩) atP
  apply frame.final_menu
  · intro j jp jm
    by_cases jh : Home v O t j
    · apply pad_heads s.trial.nn s.pair ((s.psource j).trans (gain j ⟨jp,jm⟩))
      exact fun c cp => (bills j jh c cp).trans (gain j ⟨jp,jm⟩)
    exact xHeads j ⟨jh,jp,jm⟩
  exact prior.mono (mono_value s.trial.nn _ (subset_insert _ _))

/-- [1459] end-to-end: paying the two original mixed heads on
the t cone suffices to rule out the disputed g+x branch. -/
theorem inside_mixed_closed {x : G}
    (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g})
    (guard : HomeMixed v O p t u) : False := by
  have low' := (s.mixed_low_inside hx bid guard).1
  have low (k : I) (kp : Home v O p k) := (low' k kp).le
  obtain ⟨_,_,_,_,_,_,mp⟩ := s.mixed_exterior hx bid guard
  obtain ⟨c,e,z,σ,pe,ce,zc,pose,bare,quiet,high,big⟩ := s.mixed_private_sponsor hx bid guard hm
  obtain ⟨B,τ,up,upBare,rise⟩ := s.upgrade_private pose (by rw [pe]; simp) hm bare zc quiet
  have paid (j : I) (jh : Home v O t j) (w : G) (wt : w ∈ O t) :
      value v j (insert g ((O t).erase w)) ≤ value v j (O j) := by
    apply le_of_not_gt
    intro want
    exact s.inside_no_objection up hm upBare zc wt jh want
      (fun j h => (high j h).trans (rise j)) mp low quiet big.le
  exact s.trial.no (s.inside_final pose pe ce hm bare zc big.le high low mp paid)

/-- Hook for the plain-regime selector: all its actual bare stops
are excluded without assuming original payment of the newly headed
ticket. -/
theorem inside_no_bare {x z pad : G} {P Q : Finset G} {A W : I → Finset G}
    {σ : Equiv.Perm I} {s0 : I}
    (hm : Home v O t m) (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (pose : Pose v O p t m P (O m) A σ)
    (stock : Stock C P Q (O m) pad) (src : OuterSource v O t A s0)
    (zc : z ∉ C) (old : A s0 = {z}) (step : Slide v O t A W s0 Q)
    (payP : Early.Guarded v A P) (payQ : Early.Guarded v A Q)
    (hist : Early.Guarded v O P ∨ ∃ V, Prior v C P h O t V) : False :=
  s.inside_mixed_closed hm hx bid (s.bare_home_mixed hm pose stock src zc old step payP payQ hist)

end TwoLow
#print axioms TwoLow.inside_no_objection
#print axioms TwoLow.inside_mixed_closed
#print axioms TwoLow.inside_no_bare
end EFXNPlusFive.CommonTopMenu
