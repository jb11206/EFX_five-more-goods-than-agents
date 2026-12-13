import EFXNPlusFive.CommonRivalCheap
import EFXNPlusFive.CommonRivalDear
import EFXNPlusFive.CommonThreeOld

/-! [1213] without a positive inside start. Resolve every complaint
from a real source, first at h+z, then at h+y, and finally test the
remaining high terminal. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W V : I → Finset G} {C P T M J K U D N : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d l : I} {σ τ ρ : Equiv.Perm I}

variable {α L f : G} {n : I}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem Switch.inside_source (turn : R0.Switch V ρ d)
    (ta : value v t (O t) ≤ value v t {a,u})
    (os : OffThree p t m s) (bare : V s = {α})
    (path : Walk (OnSide (OffThree p t m) (Arc v V)) s n)
    (dear : value v t {a,u} < v t α) :
    InsideY v O t m s ∧ O s = {α} ∧ Walk (YArrow v O t m) s n ∧ V n = O n := by
  have sp : ρ s ≠ p := by
    intro eq
    have sz := R0.j_size
    rw [←turn.pose.left eq,bare,card_singleton] at sz
    contradiction
  have sm : ρ s ≠ m := fun eq =>
    os.1.2 (ρ.injective (eq.trans (turn.pose.frozen _ R0.inside).symm))
  have home : Home v O t s := by
    by_contra outside
    apply turn.pose.frozen.out outside
    have sold := (turn.pose.aside sp sm).symm.trans bare
    exact .single (by simpa only [Arrow,sold,value,sum_singleton] using ta.trans_lt dear)
  have ys : InsideY v O t m s := ⟨home,os.2,os.1.2⟩
  refine ⟨ys,(turn.pose.home _ home).symm.trans bare,?_⟩
  have forward : InsideY v O t m n ∧ Walk (YArrow v O t m) s n := by
    induction path with
    | refl => exact ⟨ys,.refl⟩
    | @tail l n _ e ih =>
      have tn : Home v O t n := by
        by_contra off
        have prev := Switch.no_back R0 turn (fun _ _ => rfl) (fun r _ => turn.pose.rise r)
          l n e.1 ⟨e.2.1.1.1,off⟩ e.2.2
        exact prev.2 ih.1.1
      have yn : InsideY v O t m n := ⟨tn,e.2.1.2,e.2.1.1.2⟩
      have edge := e.2.2
      rw [Arc,turn.pose.home l ih.1.1,turn.pose.home n tn] at edge
      exact ⟨yn,ih.2.tail ⟨ih.1,yn,edge⟩⟩
  exact ⟨forward.2,turn.pose.home _ forward.1.1⟩

theorem CrossReady.no_start (ready : R0.CrossReady V ρ d r l L)
    (prot : R0.Protection) (none : ¬ ∃ s f, Starting v O t m a u s f)
    : False := by
  have noA (d) (yd : InsideY v O t m d) : value v d {a,u} ≤ value v d (O d) :=
    le_of_not_gt fun bid => none (Starting.of_claim R0.toTwoLow R0.ap yd bid)
  have ta := (R0.forced_a prot none).1.le
  have all (f e : G) (eq : ({z,y} : Finset G) = {f,e}) (fe : f=z ∨ f=y)
      (already : f=y → ∀ i, OffThree p t m i → value v i {h,z} ≤ value v i (V i)) :
      ∀ i, OffThree p t m i → value v i {h,f} ≤ value v i (V i) := by
    intro n on'
    apply le_of_not_gt
    intro bid
    obtain ⟨s,src,path⟩ := source_path (Switch.original_clear R0 ready.turn) n
    have os := OnSide.backward path on'
    have quiet (k) (ok : OffThree p t m k) : value v k (V s) ≤ value v k (V k) :=
      le_of_not_gt fun edge => src k ⟨ok,os,edge⟩
    by_cases sd : s=d
    · subst s
      apply CrossReady.active_old R0 ready ta (fun k ok => by simpa only [ready.turn.pose.left ready.turn.slot] using quiet k ok) path
      rcases fe with rfl|rfl
      · exact .inl bid
      exact .inr bid
    have stock : ∃ α, α ∉ C ∧ V s = {α} := by
      have sp : ρ s ≠ p := fun eq => sd (ρ.injective (eq.trans ready.turn.slot.symm))
      have sm : ρ s ≠ m := fun eq =>
        os.1.2 (ρ.injective (eq.trans (ready.turn.pose.frozen _ R0.inside).symm))
      have st : ρ s ≠ t := fun eq =>
        os.2 (ρ.injective (eq.trans ready.turn.pose.frozen.hole.symm))
      obtain ⟨α,ac,old⟩ := R0.paid.bare (ρ s) (by simp [sp,sm,st])
      exact ⟨α,ac,(ready.turn.pose.aside sp sm).trans old⟩
    obtain ⟨α,_,bare⟩ := stock
    have qs (k) (ok : OffThree p t m k) : v k α ≤ value v k (V k) := by
      simpa only [bare,value,sum_singleton] using quiet k ok
    rcases le_or_gt (v t α) (value v t {a,u}) with st|dear
    · exact Switch.cheap_exit R0 ready.turn ta os bare qs path eq bid.le st
    obtain ⟨ys,old,way,unchanged⟩ := Switch.inside_source R0 ready.turn ta os bare path dear
    rw [unchanged] at bid
    rcases fe with eq'|eq'
    · rw [eq'] at bid
      exact Switch.dear_z R0 ready.turn prot noA ys old dear way bid.le
    rw [eq'] at bid
    exact Switch.dear_y R0 ready.turn prot noA ys old dear way bid.le (already eq')
  have hz := all z y rfl (.inl rfl) (fun e => (R0.zy e).elim)
  have hy := all y z (pair_comm _ _) (.inr rfl) (fun _ => hz)
  exact Switch.silent R0 ready.turn prot noA hz hy

end Rivals
#print axioms Rivals.CrossReady.no_start
end
end EFXNPlusFive.CommonTopMenu

