import EFXNPlusFive.CommonSwapOffer
import EFXNPlusFive.CommonReverseStage

/-!
# The genuine two-sided assignment and strict-cycle clearance [1545 §1]

Only the original t-side is permuted to clear its cycles. The precise
labelled B winner occupies its former holder and every exterior price
is kept. No strict edge may re-enter that side from inside.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

structure SwapPost (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g a b x y w z : G)
    (B : I → Finset G) (ρ : Equiv.Perm I) (V : I → Finset G) : Prop
    extends SwapTable v C rank O p t m h u g a b x y w z B ρ where
  rack : Rack v (fun i => v i h) {b,g,x} p m (insert w (insert z {h,y})) V
  fixed : ∀ i, InX v O p t i → V i = B i
  retain : ∀ i, Other p m i → value v i (B i) ≤ value v i (V i)
  slots : ∀ i, Other p m i → V i = {b,g,x} ∨ V i = {a,u} ∨ ∃ q, V i = {q}
  shut : ∀ i j, Other p m i → InX v O p t j → Arc v V i j → InX v O p t i
  clear : Clear (OnSide (Other p m) (Arc v V))
  small : ∀ i, i ≠ p → ∀ f ∈ (O t).erase x, value v i {u,f} ≤ value v i (O i)

namespace SwapTable
variable (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
include s

theorem locked (same : ∀ i, InX v O p t i → V i = B i)
    (gain : ∀ i, Other p m i → value v i (B i) ≤ value v i (V i))
    (i j : I) (oi : Other p m i) (xj : InX v O p t j) (e' : Arc v V i j) :
    InX v O p t i := by
  refine ⟨oi.1,?_⟩
  intro ti
  have bid := ((s.pose.rise i).trans (gain i oi)).trans_lt e'
  rw [same j xj] at bid
  obtain ⟨oj,jt⟩ := s.cone.away xj
  rcases s.stage.shape j oj jt with bj|⟨q,bj⟩
  · rw [bj] at bid
    exact bid.not_ge ((s.low i (.inl ti)).1.le.trans (s.paid.paid i _ s.highest.label))
  obtain ⟨r,xr,or'⟩ := s.cone.origin j xj q bj
  rw [bj,← or'] at bid
  exact xr.2 (ti.tail bid)

theorem patch_clear (same : ∀ i, InX v O p t i → V i = B i)
    (shut : ∀ i j, Other p m i → InX v O p t j → Arc v V i j → InX v O p t i)
    (inner : Clear (OnSide (fun i => Other p m i ∧ Home v O t i) (Arc v V))) :
    Clear (OnSide (Other p m) (Arc v V)) := by
  classical
  intro S hn
  by_cases ex : ∃ i ∈ S, InX v O p t i
  · obtain ⟨r,hr,xr⟩ := ex
    obtain ⟨j,hj,src⟩ := s.cone.clearX (S.filter (InX v O p t)) ⟨r,mem_filter.mpr ⟨hr,xr⟩⟩
    obtain ⟨js,xj⟩ := mem_filter.mp hj
    refine ⟨j,js,?_⟩
    intro i hi e'
    have xi := shut i j e'.1 xj e'.2.2
    have edge := e'.2.2
    rw [Arc,same i xi,same j xj] at edge
    exact src i (mem_filter.mpr ⟨hi,xi⟩) ⟨xi,xj,edge⟩
  have all (i : I) (hi : i ∈ S) (oi : Other p m i) : Home v O t i :=
    by_contra (fun ti => ex ⟨i,hi,oi.1,ti⟩)
  obtain ⟨j,hj,src⟩ := inner S hn
  exact ⟨j,hj,fun i hi e' => src i hi ⟨⟨e'.1,all i hi e'.1⟩,
    ⟨e'.2.1,all j hj e'.2.1⟩,e'.2.2⟩⟩

theorem seat (small : ∀ i, i ≠ p → ∀ f ∈ (O t).erase x, value v i {u,f} ≤ value v i (O i)) :
    ∃ V, SwapPost v C rank O p t m h u g a b x y w z B ρ V := by
  classical
  obtain ⟨k,tk,bid⟩ := s.gate
  have rise : desk v O B p k < value v k {a,u} := by rw [s.cone.oldPrice k tk];exact bid
  have aim := rise.trans_le (major_pair s.trial.nn s.toTwoLow.hu (s.highest.best k _ s.ac))
  obtain ⟨σ,route,fixed⟩ := s.cone.mixed_path s.rev.stage tk aim
  have got := (two_mounts s.rev.stage route s.rev.six s.bills
    (fun i => s.highest.best i u s.uc) (fun i => s.highest.best i a s.ac) rise.le).2
  let A := switched B σ t {a,u}
  let R := fun i => Other p m i ∧ Home v O t i
  obtain ⟨τ,pin,up,clean⟩ := CommonOutside.settle_side v A R
  let V := fun i => A (τ i)
  have fp := pin p (fun e' => e'.1.1 rfl)
  have fm := pin m (fun e' => e'.1.2 rfl)
  have perm (i : I) (hi : Other p m i) : Other p m (τ i) :=
    ⟨fun he => hi.1 (τ.injective (he.trans fp.symm)),fun he => hi.2 (τ.injective (he.trans fm.symm))⟩
  have same (i : I) (xi : InX v O p t i) : V i = B i := by
    dsimp only [V]
    rw [pin i (fun e' => xi.2 e'.2)]
    exact unchanged xi fixed
  have gain (i : I) (hi : Other p m i) : value v i (B i) ≤ value v i (V i) := by
    have before := (got.gain i hi).trans (up i)
    simpa only [desk,ite_eq_right hi.1] using before
  have shut := s.locked same gain
  refine ⟨V,s,?_,same,gain,?_,shut,s.patch_clear same shut clean,small⟩
  · refine ⟨got.rack.sep,?_,fun i hi => got.rack.free _ (perm _ hi),?_,
      fun i hi => got.rack.shape _ (perm _ hi),fun i hi => (got.rack.paid i hi).mono (up i)⟩
    · intro c hc
      obtain ⟨j,hj,hc⟩ := got.rack.cover c hc
      refine ⟨τ.symm j,⟨?_,?_⟩,?_⟩
      · exact fun he => hj.1 ((τ.apply_symm_apply j).symm.trans ((congrArg τ he).trans fp))
      · exact fun he => hj.2 ((τ.apply_symm_apply j).symm.trans ((congrArg τ he).trans fm))
      dsimp only [V];rw [τ.apply_symm_apply];exact hc
    exact fun i j hi hj c he hf =>
      τ.injective (got.rack.uniq _ _ (perm _ hi) (perm _ hj) c he hf)
  intro i hi
  dsimp only [V,A,switched]
  by_cases eq : σ (τ i) = t
  · rw [ite_eq_left eq];exact .inr (.inl rfl)
  rw [ite_eq_right eq]
  exact (s.stage.shape _ (route.moves _ (perm _ hi)) eq).imp_right Or.inr

#print axioms seat

end SwapTable
end EFXNPlusFive.CommonTopMenu
