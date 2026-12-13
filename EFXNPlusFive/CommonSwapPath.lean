import EFXNPlusFive.CommonSwapDirect
import EFXNPlusFive.CommonRemount

/-!
# Source extraction with the actual exterior packets fixed [1547]

The predecessor set excludes both centres and the old p-cone. A strict
predecessor of an unchanged old label in this set stays in the set.
The new t pair has no strict predecessor at all on the desk.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

structure SwapPath (v : I → G → ℝ) (A : I → Finset G) (p m r k : I)
    (σ : Equiv.Perm I) (Y : Finset G) : Prop where
  src : Other p m r
  dst : Other p m k
  paid : ∀ i, Other p m i → value v i (A r) ≤ value v i (A i)
  path : Route (OnSide (Other p m) (Arc v A)) r k σ
  grant : Delivery v A p m r k σ Y

theorem swap_path {L : I → Prop}
    (sub : ∀ i, L i → Other p m i) (closed : ∀ i j, Other p m i → L j → Arc v A i j → L i)
    (clear : Clear (OnSide L (Arc v A))) (lk : L k) (bid : value v k (A k) ≤ value v k Y) :
    ∃ r σ, L r ∧ SwapPath v A p m r k σ Y := by
  obtain ⟨r,src,reach⟩ := source_path clear k
  have lr := OnSide.backward reach lk
  obtain ⟨σ,path⟩ := route clear reach
  have step (i j : I) (e' : OnSide L (Arc v A) i j) :
      OnSide (Other p m) (Arc v A) i j := ⟨sub i e'.1,sub j e'.2.1,e'.2.2⟩
  have path' : Route (OnSide (Other p m) (Arc v A)) r k σ := by
    refine ⟨path.endslot,fun i ik => (path.loose i ik).imp_right (step _ _),?_⟩
    intro i ne
    exact ⟨Relation.ReflTransGen.mono step _ _ (path.along i ne).1,
      Relation.ReflTransGen.mono step _ _ (path.along i ne).2⟩
  have ok := sub k lk
  refine ⟨r,σ,lr,sub r lr,ok,?_,path',?_,?_,path.endslot,?_,bid⟩
  · intro i hi
    exact le_of_not_gt fun e' => src i ⟨closed i r hi lr e',lr,e'⟩
  · exact (path'.loose p ok.1.symm).resolve_right (fun e' => e'.1.1 rfl)
  · exact (path'.loose m ok.2.symm).resolve_right (fun e' => e'.1.2 rfl)
  intro i _ ik
  rcases path.loose i ik with e'|e'
  · rw [e']
  exact le_of_lt e'.2.2

namespace SwapTable
variable (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
include s

theorem fpost (want : value v t (O t) ≤ value v t {u,y}) :
    ∃ V, Rack v (fun i => v i h) {b,g,x} p m (insert w (insert z {h,a})) V ∧
      V t = {u,y} ∧ (∀ i, i ≠ t → V i = B i) ∧
      ∀ i, Other p m i → value v i (O i) ≤ value v i (V i) := by
  have tr : Travel v (desk v O B p) B p m t t (Equiv.refl I) := by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i hi _
    simp [desk,hi.1]
  have use := s.stage.install tr s.bills {u,y} (insert w (insert z {h,a}))
    (by intro q; simp only [mem_insert,mem_singleton]; tauto)
    (by
      intro q hq
      rcases mem_insert.mp hq with he|he
      · rw [he];simp [s.rev.uy,(s.zn s.uc).symm,s.toTwoLow.hu.symm,s.ua]
      rw [mem_singleton.mp he];simp [s.yw,(s.zn s.yc).symm,s.hy.symm,s.ay.symm])
    (.inr (.inr ⟨u,y,rfl,fun i => s.highest.best i _ s.uc,fun i => s.highest.best i _ s.yc⟩))
    (by rw [s.cone.oldPrice t .refl]; exact want)
  exact ⟨_,use.rack,use.endpoint,fun i ne => by simp [switched,ne],
    fun i hi => (s.bigger i hi).trans (use.gain i hi)⟩

theorem t_supplier (bill : NonCentral v O p t x u)
    (ft : V t = {u,y}) (old : ∀ i, i ≠ t → V i = B i)
    (gain : ∀ i, Other p m i → value v i (O i) ≤ value v i (V i))
    (ti : Home v O t i) (pi' : ¬ Home v O p i) (it : i ≠ t) (im : i ≠ m)
    (bid : value v i (O i) < value v i {a,g}) :
    ∃ r σ, SwapPath v V p m r i σ {h,a} ∧ (r = t ∨ ∃ q, V r = {q}) := by
  let L := fun j => Other p m j ∧ ¬ Home v O p j
  have home (j : I) (hj : L j) : Home v O t j := by
    rcases (s.toTwoLow.origins j).resolve_left hj.2 with yes|yes
    · exact yes
    exact s.hm.trans yes
  have prev (j : I) (hj : L j) (jt : j ≠ t) : V j = O j :=
    (old j jt).trans (s.pose.home j (home j hj))
  have safe (j : I) (hj : Other p m j) : ¬ Arc v V j t := by
    unfold Arc; rw [ft]
    by_cases jt : j = t
    · rw [jt,ft]; exact lt_irrefl _
    exact not_lt_of_ge ((bill j hj.1 jt y s.ye).trans (gain j hj))
  have closed (j k : I) (hj : Other p m j) (hk : L k) (e' : Arc v V j k) : L j := by
    have kt : k ≠ t := fun eq => safe j hj (eq ▸ e')
    rw [Arc,prev k hk kt] at e'
    exact ⟨hj,fun pj => hk.2 (pj.tail ((gain j hj).trans_lt e'))⟩
  have clear : Clear (OnSide L (Arc v V)) := by
    intro S hn
    by_cases ht : t ∈ S
    · exact ⟨t,ht,fun j _ e' => safe j e'.1.1 e'.2.2⟩
    obtain ⟨k,hk,src⟩ := s.trial.clear S hn
    refine ⟨k,hk,?_⟩
    intro j hj e'
    have e'' := e'.2.2
    rw [Arc,prev k e'.2.1 (fun eq => ht (eq ▸ hk))] at e''
    exact src _ hj ((gain j e'.1.1).trans_lt e'')
  have li : L i := ⟨⟨fun eq => pi' (by rw [eq];exact .refl),im⟩,pi'⟩
  have aim : value v i (V i) ≤ value v i {h,a} := by
    rw [old i it,s.pose.home i ti]
    rw [pair_comm] at bid
    exact bid.le.trans (major_pair s.trial.nn s.ha (s.highest.best _ _ s.toTwoLow.spare.mem))
  obtain ⟨r,σ,lr,grant⟩ := swap_path (fun _ hj => And.left (show L _ from hj)) closed clear li aim
  refine ⟨r,σ,grant,?_⟩
  by_cases rt : r = t
  · exact .inl rt
  obtain ⟨q,_,bare⟩ := s.paid.bare r (by simp [lr.1.1,rt,lr.1.2])
  exact .inr ⟨q,(prev r lr rt).trans bare⟩

#print axioms t_supplier

end SwapTable
end EFXNPlusFive.CommonTopMenu
