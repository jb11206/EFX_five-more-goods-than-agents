import EFXNPlusFive.CommonReverseStage

/-!
# The low reverse-cone branch [1466]

The two-arm stage is discharged without choosing in advance which arm
could be disputed. A source path is rerouted to any unpaid head of the
last triple. Finally we revert to the unupgraded mixed assignment, give
the other top pair to p, the private singleton to m and T+g to t.
-/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk Clear Route)
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {B Q : I → Finset G}
  {rank : I → ℕ} {h u g c e x w b : G} {p t m i j r k : I} {σ : Equiv.Perm I}

namespace Stage
variable (s : Stage v C rank B p t m h u g c e σ w x Q)
include s

theorem source_price (hr : Zone v B p t m r)
    (src : ∀ i, Zone v B p t m i → value v i (Q r) ≤ value v i (Q i)) :
    v m w ≤ value v m (Q r) ∨
      ∃ z, Q r = {z} ∧ ∀ i, i ≠ p → i ≠ m → v i z ≤ value v i (Q i) := by
  rcases s.pieces r hr with active|⟨l,z,out,old,bare⟩
  · rw [active]
    exact .inl (s.protectedRow m s.frame.pm.symm)
  have eq := old.trans bare
  refine .inr ⟨z,eq,?_⟩
  intro i ip im
  by_cases ti : Walk (Arc v B) t i
  · have paid : value v i (B l) ≤ value v i (B i) :=
      le_of_not_gt (fun edge => out (ti.tail edge))
    have high := paid.trans (s.floor i ip im)
    simpa only [bare,value,sum_singleton] using high
  have high := src i ⟨ti,ip,im⟩
  simpa only [eq,value,sum_singleton] using high

theorem zone_heads (clr : Clear (OnSide (Zone v B p t m) (Arc v Q)))
    (hk : Zone v B p t m k) : Heads v k (insert x (B p)) (value v k (Q k)) := by
  intro z hz
  apply le_of_not_gt
  intro bid
  obtain ⟨r,src,path⟩ := Quartet.source_path clr k
  have hr := OnSide.backward path hk
  obtain ⟨ρ,route⟩ := Quartet.route clr path
  have pf : ρ p = p := by
    by_contra moved
    exact (OnSide.forward (route.along _ moved).1 hr).2.1 rfl
  have mf : ρ m = m := by
    by_contra moved
    exact (OnSide.forward (route.along _ moved).1 hr).2.2 rfl
  obtain ⟨τ,fired⟩ := fired_of_route (v:=v) (Q:=Q) (b:=z)
    route (fun _ _ h' => h'.2.2) pf mf hr.2.1 s.frame.pm
    (by rw [s.frame.whole]; exact bid.le)
  apply s.frame.source_return hz (mem_insert_self x (B p)) hr.2.2 hr.2.1 fired
    (s.source_price hr (fun i hi => le_of_not_gt (fun edge => src i ⟨hi,hr,edge⟩)))
  rw [erase_insert s.xp]
  exact s.at_p

theorem impossible (clr : Clear (OnSide (Zone v B p t m) (Arc v Q))) : False := by
  apply s.frame.final_menu
  · intro i ip im
    by_cases ti : Walk (Arc v B) t i
    · exact pad_heads s.trial.nn s.pair ((s.psource i).trans (s.floor i ip im))
        (fun _ ha => (s.both ha ti).trans (s.floor i ip im))
    exact s.zone_heads clr ⟨ti,ip,im⟩
  exact s.at_p.mono (mono_value s.trial.nn p (subset_insert _ _))

end Stage

theorem Dispute.impossible (s : Dispute v C rank B p t m h u g c e σ w x) : False := by
  obtain ⟨_,a⟩ := s.build
  obtain ⟨_,b,clr⟩ := a.settle
  exact b.impossible clr

namespace Reverse
variable (s : Reverse v C rank B p t m h u g c e σ w)
include s

theorem paid_alternate (ti : Walk (Arc v B) t i) (hx : x ∈ B t) :
    value v i (alt (B t) x g) ≤ value v i (B i) :=
  le_of_not_gt fun bid =>
    (show Dispute v C rank B p t m h u g c e σ w x from ⟨s,hx,i,ti,bid⟩).impossible

theorem price_menu {a : ℝ} (high : v i h ≤ a) (wholeT : value v i (B t) ≤ a)
    (each : ∀ z ∈ B t, value v i (alt (B t) z g) ≤ a) :
    Buys v {c,u} (insert g (B t)) {h,e} i a := by
  have cap (z : G) (hz : z ∈ C) := (s.highest.best i z hz).trans high
  refine ⟨pair_heads s.trial.nn (cap _ (s.active s.carried)) (cap _ s.live_u),?_,
    pair_heads s.trial.nn high (cap _ (s.active s.other))⟩
  intro z hz
  by_cases zg : z = g
  · rw [zg,erase_insert (s.spare.free t)]
    exact wholeT
  rw [erase_insert_of_ne (Ne.symm zg)]
  exact each _ ((mem_insert.mp hz).resolve_left zg)

theorem exterior_menu {a : ℝ} (pi : Walk (Arc v B) p i) (high : value v i {h,g} ≤ a) :
    Buys v {c,u} (insert g (B t)) {h,e} i a := by
  have cap := (atom_le s.trial.nn i (show h ∈ ({h,g} : Finset G) by simp)).trans high
  exact s.price_menu cap ((s.low i pi).trans cap)
    (fun z _ => (s.alternate_price pi z).trans high)

theorem impossible : False := by
  let τ := (Equiv.swap p m).trans σ
  let A := board B p t m {c,u} (insert g (B t)) {h,e}
  obtain ⟨pt,pm,tm⟩ := CommonTopMenu.distinct s.paid
  apply s.trial.no
  apply board_finish s.trial.nn s.paid s.final_parts τ
  intro i
  change Buys _ _ _ _ i (value v i (A (τ i)))
  by_cases ip : i = p
  · have toM : τ p = m := by simp [τ,s.fix_m]
    rw [ip,toM,show A m = {h,e} by simp [A,board,pm.symm,tm.symm]]
    apply s.exterior_menu .refl
    rw [pair_comm h g,pair_comm h e]
    exact swap_price s.hg.symm (s.off_top s.other).symm
      (s.spare_at_pair (by simp) s.pair s.other)
  by_cases im : i = m
  · have toP : τ m = σ p := by simp [τ]
    have hp := s.chosen.stays p s.root
    have first : A (σ p) = {w} := by
      simp only [A,board,ite_eq_right s.nontrivial,ite_eq_right hp.not_t,ite_eq_right hp.not_m]
      exact s.oldFirst
    rw [im,toP,first]
    exact s.exterior_menu s.reaches_m (by simpa only [value,sum_singleton] using s.aboveG.le)
  have same : τ i = σ i := congrArg σ (Equiv.swap_apply_of_ne_of_ne ip im)
  have floor : value v i (hold B p c u σ i) ≤ value v i (A (τ i)) := by
    rw [same]
    by_cases slot : σ i = p
    · simp [A,board,hold,seated,swapIn,slot]
    have off : σ i ≠ m := fun eq => im (σ.injective (eq.trans s.fix_m.symm))
    rw [hold,seated_off slot]
    by_cases it : σ i = t
    · rw [it,show A t = insert g (B t) by simp [A,board,pt.symm]]
      exact mono_value s.trial.nn i (subset_insert _ _)
    simp [A,board,slot,it,off]
  by_cases ti : Walk (Arc v B) t i
  · have price := (s.chosen.gain i).trans floor
    exact s.price_menu ((s.paid.paid i h s.highest.label).trans price)
      ((s.tsource i).trans price) (fun _ hz => (s.paid_alternate ti hz).trans price)
  exact s.exterior_menu (s.reaches_outside ti) ((s.exterior_high ti).trans floor)

end Reverse

/-- Consequently an unpaid g+x when m is outside the t cone forces
a genuine *strict* counterprice to T ≤ h somewhere on the p cone. -/
theorem Outside.reverse_cut (s : Outside v C rank B p t m h u g)
    (hx : x ∈ B t) (bid : value v i (B i) < value v i {x,g}) :
    ∃ k, Walk (Arc v B) p k ∧ v k h < value v k (B t) := by
  obtain ⟨c,e,σ,w,a⟩ := s.unpaid_start hx bid
  by_contra! low
  exact (show Reverse v C rank B p t m h u g c e σ w from ⟨a,low⟩).impossible

#print axioms Reverse.impossible
#print axioms Outside.reverse_cut
end EFXNPlusFive.CommonOutside
