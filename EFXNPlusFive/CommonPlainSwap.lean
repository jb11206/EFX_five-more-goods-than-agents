import EFXNPlusFive.CommonPlainG
import EFXNPlusFive.CommonBExit
import EFXNPlusFive.CommonSwapTable

/-! Assemble the two real low seats and the winning swapped table.
The early G-pair offers, the plain pair choice and the final swapped
maximisation all keep the original private sponsor z. The new winning
T-index need not be the initial disputed one or the first mounted one. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_swap_data (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g}) (ab : O p = {a,b}) (ne : a ≠ b)
    (mark : Wants v O t {a,g}) :
    ∃ q y w z B ρ, SwapTable v C rank O p t m h u g a b q y w z B ρ ∧
      Whole v O {b,g} ∧ (∀ f ∈ O t, Whole v O {b,f}) ∧
      (∀ j, Home v O t j → value v j {b,u} ≤ value v j (O j)) ∧
      value v p (insert g (O t)) < v p h ∧
      ∀ r ∈ O t, ∃ e ∈ ({a,g} : Finset G), ∃ D π,
        Pose v O p t m {e,r} (O m) D π ∧ D p = {z} := by
  have bad : ¬ HomeMixed v O p t u := s.inside_mixed_closed hm hx bid
  obtain ⟨z,V,τ,pose,bare,zc,quiet,cap⟩ := s.plain_sponsor hm hx bid
  have pout : ¬ Home v O t p := fun path => (distinct s.paid).1 (s.psource.no_entry path).symm
  have xg : x ≠ g := fun eq => s.spare.free t (eq ▸ hx)
  obtain ⟨P,Q,A,σ,d⟩ := plain_choose (fun A => A p = {z}) pose (s.plain_g_parts hx)
    (card_pair xg) ⟨p,pout,mono_value s.trial.nn p subset_union_left⟩ bare
  have low := s.plain_pg_low hm bad d quiet cap
  have bank := s.plain_b_bank hm hx bid ab ne mark
  have closed : ∀ j, Home v O t j → value v j {b,u} ≤ value v j (O j) :=
    fun _ tj => s.no_b_arm_of_g hm ab ne low bank hx bid pose bare zc quiet tj
  have gate : Wants v O t {a,u} := by
    by_contra no
    apply bad
    intro j tj c cp
    rw [ab] at cp
    rcases mem_insert.mp cp with rfl | cb
    · exact le_of_not_gt fun yes => no ⟨j,tj,yes⟩
    rw [mem_singleton.mp cb]
    exact closed j tj
  obtain ⟨bg,off⟩ := s.plain_named hm bad ab mark d quiet cap
  obtain ⟨f,ft,seat,_⟩ := off.resolve_left (fun ⟨j,tj,want⟩ => want.not_ge (closed j tj))
  obtain ⟨W,π,initial,rise,held,allG⟩ := s.plain_triple_g hm ab zc quiet cap d gate ft seat
  obtain ⟨k,tk,mixed⟩ := gate
  have bankM := s.plain_sponsor_pays hm hx bid pose bare zc quiet
  have early := s.full_g_disjoint hm bad ab bank ab ne tk mixed hx pose bare zc quiet low.le cap bankM
  have cheap := s.plain_sponsor_heads hm hx bid pose bare zc quiet
  obtain ⟨q,B,ρ,win⟩ := s.swapped_winner hm bad ab zc quiet cap bg bank d ft initial rise held allG early cheap
  obtain ⟨y,w,_,eq⟩ := card_eq_two.mp (show ((O t).erase q).card = 2 by
    rw [card_erase_of_mem win.label,s.triple])
  refine ⟨q,y,w,z,B,ρ,⟨s,win,hm,ab,eq,zc,quiet,⟨k,tk,mixed⟩⟩,bg,bank,closed,low,?_⟩
  intro r rt
  by_cases xr : x = r
  · subst r
    exact ⟨g,by simp,V,τ,by rw [pair_comm];exact pose,bare⟩
  obtain ⟨D,π',seat',held',_⟩ := s.restricted_active_exit hm bad ab (bank r rt) ab ne tk mixed
    rt (mem_erase.mpr ⟨xr,hx⟩) pose bare zc quiet low.le cap bankM
  exact ⟨a,by simp,D,π',seat',held'⟩

theorem plain_swap_marked (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g}) (ab : O p = {a,b}) (ne : a ≠ b)
    (mark : Wants v O t {a,g}) :
    ∃ q y w z B ρ, SwapTable v C rank O p t m h u g a b q y w z B ρ ∧
      Whole v O {b,g} ∧ (∀ f ∈ O t, Whole v O {b,f}) ∧
      (∀ j, Home v O t j → value v j {b,u} ≤ value v j (O j)) ∧
      value v p (insert g (O t)) < v p h := by
  obtain ⟨q,y,w,z,B,ρ,win,bg,bank,closed,low,_⟩ := s.plain_swap_data hm hx bid ab ne mark
  exact ⟨q,y,w,z,B,ρ,win,bg,bank,closed,low⟩

theorem plain_swap_full (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g}) :
    ∃ a b q y w z B ρ, SwapTable v C rank O p t m h u g a b q y w z B ρ ∧
      (∃ j, Home v O t j ∧ ¬ Home v O p j ∧ j ≠ t ∧ j ≠ m ∧
        value v j (O j) < value v j {a,g}) ∧
      Whole v O {b,g} ∧ (∀ f ∈ O t, Whole v O {b,f}) ∧
      ∀ r ∈ O t, ∃ e ∈ ({a,g} : Finset G), ∃ D π,
        Pose v O p t m {e,r} (O m) D π ∧ D p = {z} := by
  obtain ⟨a,b,j,ab,ne,tj,pj,jt,jm,offer⟩ := s.plain_mark hm hx bid
  obtain ⟨q,y,w,z,B,ρ,win,bg,bank,_,_,act⟩ := s.plain_swap_data hm hx bid ab ne ⟨j,tj,offer⟩
  exact ⟨a,b,q,y,w,z,B,ρ,win,⟨j,tj,pj,jt,jm,offer⟩,bg,bank,act⟩

theorem plain_swap (hm : Home v O t m) (hx : x ∈ O t)
    (bid : value v i (O i) < value v i {x,g}) :
    ∃ a b q y w z B ρ, SwapTable v C rank O p t m h u g a b q y w z B ρ ∧
      (∃ j, Home v O t j ∧ ¬ Home v O p j ∧ j ≠ t ∧ j ≠ m ∧
        value v j (O j) < value v j {a,g}) := by
  obtain ⟨a,b,j,ab,ne,tj,pj,jt,jm,offer⟩ := s.plain_mark hm hx bid
  obtain ⟨q,y,w,z,B,ρ,win,_⟩ := s.plain_swap_marked hm hx bid ab ne ⟨j,tj,offer⟩
  exact ⟨a,b,q,y,w,z,B,ρ,win,j,tj,pj,jt,jm,offer⟩

end TwoLow
end EFXNPlusFive.CommonTopMenu
