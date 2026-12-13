import EFXNPlusFive.CommonAltStage

/-!
# A disjoint exit after installing the alternate triple [1844]

Start at an actual pose, not a history or hypothetical earlier ticket.
The original private label is the same throughout this argument. The
centre tests take direct head-price receipts rather than the stronger
low-side decomposition. A surviving strict move is on a genuine
exterior path and gives the next actual pose, with its p label fixed.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

namespace TwoLow

theorem alt_exit (d : TwoLow v C rank O p t m h u g)
    (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (ab : O p = {a,b}) (xt : x ∈ O t)
    (pose : Pose v O p t m (insert g ((O t).erase x)) (O m) A σ)
    (zp : A p = {z}) (zc : z ∉ C)
    (priv : ∀ i, i ≠ p → v i z ≤ value v i (O i))
    (pay : Early.Guarded v A (insert g ((O t).erase x)))
    (oldb : Whole v O {b,x})
    (cheap : Heads v p (insert g ((O t).erase x)) (v p h))
    (cap : v m h ≤ v m z) (paid : Heads v m (insert g ((O t).erase x)) (v m z)) :
    ∃ B τ, Pose v O p t m {a,x} (O m) B τ ∧ B p = {z} ∧ Rise v A B ∧
      ∃ i, value v i (A i) < value v i (B i) := by
  let D := insert g ((O t).erase x)
  let price := desk v O A p
  have nn := d.trial.nn
  have parts := d.alt_parts xt
  have base := d.inside_setup hm
  have dc : D.card = 3 := d.alt_size xt
  have large : 2 ≤ D.card := by rw [dc]; decide
  have six := d.alternate_six xt ab zc
  have core : core8 D h u a b x = C := d.alternate_core xt ab
  have stage : Stage D {h,u,z,a,b,x} p m t A := by
    have eq : insert z (insert x (O p) ∪ O m) = ({h,u,z,a,b,x} : Finset G) := by
      ext y; rw [ab,d.topPair]; simp only [mem_insert,mem_union,mem_singleton]; tauto
    rw [← eq]
    exact d.desk_stage hm pose parts large zp
  have cone := d.desk_cone hm pose large
  have selected : Early.PriorityMax rank (fun Q i => value v i (Q i))
      (CommonTopRepair.Joint v (core8 D h u a b x)) O := by rw [core]; exact d.trial.best
  have top (i : I) (y : G) (hy : y ∈ core8 D h u a b x) :=
    d.highest.best i y (core ▸ hy)
  have floor (i : I) : value v i (O i) ≤ price i := by
    by_cases ip : i = p
    · simp [price,desk,ip]
    simpa only [price,desk,ite_eq_right ip] using pose.rise i
  have gain : price p < v p z := by
    have ne : A p ≠ O p := by
      intro e'
      have h' := d.pair
      rw [←e',zp,card_singleton] at h'; contradiction
    simpa [price,desk,zp,value] using (pose.more p).resolve_left ne
  have bills (i : I) : Pays v (fun y => v y h) D i (price i) := by
    refine ⟨(base.cap i).trans (floor i), ?_⟩
    by_cases ip : i = p
    · subst i; exact Heads.raise cheap ((base.cap p).trans (floor p))
    simp only [price,desk,ite_eq_right ip]
    exact pay i
  have ps := (bills p).mono gain.le
  have ms : Pays v (fun y => v y h) D m (v m z) := ⟨cap,paid⟩
  have priv' (i : I) (hi : Other p m i) := (priv i hi.1).trans (floor i)
  unfold HomeMixed at bad
  push Not at bad
  obtain ⟨k,tk,c,cp,bid⟩ := bad
  have cm := (d.paid.active p (by simp)).2 cp
  have rise : price k < value v k {c,u} := by rw [show price k = _ from cone.oldPrice k tk]; exact bid
  have aim := rise.trans_le (major_pair nn d.hu (d.highest.best k c cm))
  obtain ⟨ρ, travel, fixed⟩ := cone.mixed_path stage tk aim
  obtain ⟨e, arms⟩ : ∃ e : G, (c = a ∧ e = b) ∨ (c = b ∧ e = a) := by
    rw [ab,mem_insert,mem_singleton] at cp
    rcases cp with h'|h'
    · exact ⟨b,.inl ⟨h',rfl⟩⟩
    exact ⟨a,.inr ⟨h',rfl⟩⟩
  have rev : Six h u z c e x := by
    rcases arms with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact six
    exact six.reverse
  have stk : Stage D {h,u,z,c,e,x} p m t A := by
    rw [show ({h,u,z,c,e,x} : Finset G) = {h,u,z,a,b,x} by
      rcases arms with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      ext y; simp only [mem_insert,mem_singleton]; tauto]
    exact stage
  have ep : e ∈ O p := by
    rw [ab]
    rcases arms with ⟨_,h'⟩|⟨_,h'⟩ <;> simp [h']
  obtain ⟨ret, mix⟩ := two_mounts stk travel rev (fun i _ => bills i)
    (fun i => top i u (by simp [core8])) (fun i => d.highest.best i c cm) rise.le
  have ce : ({c,e,x} : Finset G) = {a,b,x} := by
    rcases arms with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    ext y; simp only [mem_insert,mem_singleton]; tauto
  rw [ce] at ret
  have three : ({a,b,x} : Finset G).card = 3 := by
    rw [card_insert_of_notMem six.cfree, card_pair six.efree]
  have cut (i : I) (y : G) (hy : y ∈ ({a,b,x} : Finset G)) : v i y ≤ v i h := by
    apply top
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> simp [core8]
  have oldp (i : I) : value v i {a,b} ≤ price i := by
    rw [←ab]; exact (d.psource i).trans (floor i)
  have ph : v p h ≤ value v p {a,b} := ab ▸ base.cap p
  rcases centre_or_request nn ret.rack three six.sfree cut ps ms
      (fun i hi => (priv' i hi).trans (ret.gain i hi)) ph cheap
      (fun i hi => (oldp i).trans (ret.gain i hi))
      (fun i hi => ((oldb i).trans (floor i)).trans (ret.gain i hi))
      with done|⟨_,_,j,hj,strict⟩
  · exact (d.trial.no done).elim
  have demand := (ret.gain j hj).trans_lt strict
  have xj : InX v O p t j := by
    refine ⟨hj.1,fun tj => ?_⟩
    obtain ⟨τ, path⟩ := cone.old_path stage tj
    exact (r_exclusion stage six dc nn top bills gain path selected floor).not_gt demand
  obtain ⟨r, τ, xr, src, path⟩ := cone.source xj
  obtain ⟨ro,rt⟩ := cone.away xr
  have want : value v j (A j) < value v j {a,x} := by
    rw [← cone.newPrice _ xj]; exact demand
  by_cases active : σ r = p
  · have walk : Walk (XArrow v O A p t) r j := by
      by_cases jr : j = r
      · rw [jr]
      exact (path.along j (by rw [path.endslot]; exact Ne.symm jr)).1
    have way : Walk (Away v O t A) r j :=
      Relation.ReflTransGen.mono (fun _ _ he => ⟨he.1.2,he.2.1.2,he.2.2⟩) _ _ walk
    obtain ⟨B, act⟩ := give pose.clear way xj.2 want
    obtain ⟨ρ, cur⟩ := pose.shift_left active act
    exact ⟨B,ρ,cur,hold_private d.paid priv pose parts large zp active act,
      act.better.rise,act.improved⟩
  have nm : σ r ≠ m := fun e' => pose.frozen.out xr.2 (e'.symm ▸ hm)
  obtain ⟨q,_,bare⟩ := pose.aside_mem d.paid xr.2 active nm
  have route := delivery_of_path (Q := switched A ρ t {c,u}) cone path xj
    (fun _ xi => unchanged xi fixed) want
  have qs := cone.bare_price xr bare src
  have real : switched A ρ t {c,u} r = {q} := (unchanged xr fixed).trans bare
  have hx : h ≠ x := fun eq => six.hfree (by rw [eq];simp)
  exact (d.trial.no (bare_return nn mix.rack ro real rev.skip.1 rev.skip.2
    (fun i => d.highest.best _ e ((d.paid.active p (by simp)).2 ep))
    (fun i => top i x (by simp [core8])) (top j a (by simp [core8])) hx
    (fun i hi => (qs i hi).trans (mix.gain i hi))
    (fun i hi => (priv' i hi).trans (mix.gain i hi))
    cheap ps.1 ms route)).elim

end TwoLow
#print axioms TwoLow.alt_exit
end EFXNPlusFive.CommonTopMenu
