import EFXNPlusFive.CommonTopPCut

/-! First physical p-origin crossing. The opposite arm b+z must be
paid because its purchase would expose the fixed home objection a+g. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B N : I → Finset G} {Q J Y : Finset G} {q y w c d l : G} {s : I}
variable {d₀ d₁ : I} {X : Finset I}


structure PLaunch (v : I → G → ℝ) (O : I → Finset G)
    (p t m : I) (h u g z a b : G) (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m {a,z} (O m) A σ
  home : HomeGuard v O t {a,z}
  ticket : Whole v A (Ticket O t g z)
  pair : Whole v A {b,z}
  expensive : ∃ y ∈ insert u (O p), max (value v t {h,z}) (value v t (Ticket O t g z)) <
      value v t ((insert u (O p)).erase y)

namespace PStart
variable (F : PStart v C rank O p t m h u g z a b)
include F

theorem not_bare (D : Pose v O p t m (Ticket O t g z) (O m) A σ)
    (cx : x ∈ O p) (src : OuterSource v O t A s) (np : σ s ≠ p) (nm : σ s ≠ m)
    (act : Slide v O t A B s {x,z}) : False := by
  obtain ⟨y,xy,pp⟩ := split_pair F.pair cx
  have cy : y ∈ O p := by rw [pp];simp
  obtain ⟨q,k,eq,out,buy,cost⟩ := F.bare_price D cx cy xy pp src np nm act
  have off : ¬ Home v O t k := by
    intro hk
    have old := act.rest D.home k hk
    exact F.toTwoLow.spare.free k (by rw [← old,buy];simp [Ticket])
  have sub : ({x,z} : Finset G) ⊆ insert z (O p) :=
    insert_subset (mem_insert_of_mem cx) (singleton_subset_iff.mpr (by simp))
  have patch := F.parts.into (by rw [F.dc_three];decide)
    (card_pair (F.pt_ne cx F.zt)).ge F.mc_two.ge sub
  by_cases same : B k = A k
  · have slot : k = σ.symm p := D.injective_off F.paid patch
      (fun e => off (e ▸ (.refl : Home v O t t)))
      (fun e => (distinct F.paid).1
        ((σ.apply_symm_apply p).symm.trans ((congrArg σ e).trans D.frozen.hole)))
      ((same.symm.trans buy).trans (D.left (σ.apply_symm_apply p)).symm)
    have kt : k ≠ t := fun e => off (e ▸ (.refl : Home v O t t))
    have st : s ≠ t := fun e => src.1 (e ▸ (.refl : Home v O t t))
    exact F.cut (τ := Equiv.swap k s) D src np nm eq out cost
      (Equiv.swap_apply_of_ne_of_ne kt.symm st.symm) (Equiv.swap_apply_left ..)
      (.inr ⟨(Equiv.swap_apply_right ..).trans slot,
        fun i ik is' => Equiv.swap_apply_of_ne_of_ne ik is'⟩)
  obtain ⟨τ,path⟩ := route D.clear (D.provenance F.paid patch act same)
  exact F.cut D src np nm eq out cost (away_fixed off path).hole path.endslot
    (.inl (fun i ik => (path.loose _ ik).imp_right (fun e => e.2.2)))

theorem from_ticket (D : Pose v O p t m (Ticket O t g z) (O m) A σ)
    (cx : x ∈ O p) (bad : ¬ Whole v A {x,z}) :
    ∃ B τ, Pose v O p t m {x,z} (O m) B τ ∧ Whole v B (Ticket O t g z) ∧ Rise v A B := by
  obtain ⟨s,k,B,src,path,bid,act⟩ := launch D.clear ((F.mz cx D).at_home D.home) bad
  have nm : σ s ≠ m := F.not_m D cx bid path
  have sp : σ s = p := by_contra (fun np => F.not_bare D cx src np nm act)
  obtain ⟨τ,next⟩ := D.shift_left sp act
  have paid := F.thome.source D.home src (D.left sp)
  exact ⟨B,τ,next,paid.up act.better.rise,act.better.rise⟩

theorem remaining (xy : x ≠ y) (pp : O p = {x,y}) :
    Parts C {x,z} (insert y (Ticket O t g z)) (O m) := by
  have S := F.parts
  have yp : y ∈ O p := by rw [pp];simp
  rw [pp,show (insert z {x,y} : Finset G) = insert y {x,z} by
    ext l;simp only [mem_insert,mem_singleton];tauto] at S
  exact S.back (by simp [xy.symm,F.pt_ne yp F.zt])

theorem b_paid (D : Pose v O p t m (Ticket O t g z) (O m) A σ) : Whole v A {b,z} := by
  by_contra bad
  obtain ⟨B,τ,next,_,_⟩ := F.from_ticket D F.bp bad
  have S := F.remaining F.ab.symm (F.pp.trans (pair_comm a b))
  have ag : a ≠ g := fun e => F.toTwoLow.spare.free p (e ▸ F.ap)
  have sub : ({a,g} : Finset G) ⊆ insert a (Ticket O t g z) :=
    insert_subset (by simp) (singleton_subset_iff.mpr (by simp [Ticket]))
  have home := next.house F.trial.toSelected
    (S.into (card_pair (F.pt_ne F.bp F.zt)).ge (card_pair ag).ge F.mc_two.ge sub)
    (F.toTwoLow.pair_guarded (F.pc F.bp) F.zc)
    (F.toTwoLow.pair_guarded (F.pc F.ap) F.toTwoLow.spare.mem) (fun i => F.paid.efx i m)
  obtain ⟨_,path,want⟩ := F.want
  exact home.member _ path want

theorem launch_p (D : Pose v O p t m (Ticket O t g z) (O m) A σ) :
    ∃ B τ, PLaunch v O p t m h u g z a b B τ := by
  have bz := F.b_paid D
  have bad : ¬ Whole v A {a,z} := by
    obtain ⟨x,hx,unpaid⟩ := F.request D
    rw [F.pp,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact unpaid
    exact (unpaid bz).elim
  obtain ⟨B,τ,next,paid,up⟩ := F.from_ticket D F.ap bad
  unfold Whole at bad
  push Not at bad
  obtain ⟨k,bid⟩ := bad
  exact ⟨B,τ,next,F.mz F.ap D,paid,bz.up up,F.E_above D F.ap bid⟩

theorem repeat_at (lt' : l ∈ O t)
    (strict : ∃ i, value v i (O i) < value v i (Ticket O t g l)) :
    PStart v C rank O p t m h u g l a b ∧ ∃ A σ, PLaunch v O p t m h u g l a b A σ := by
  have L := F.toTwoLow
  have other : PStart v C rank O p t m h u g l a b :=
    ⟨L,F.outside,F.mixed,F.pp,F.ab,F.want,lt',strict⟩
  obtain ⟨k,bid⟩ := strict
  have path := L.path_for_alt lt' F.mixed bid
  have ok := (L.alternate_prices F.mixed lt' bid).1
  obtain ⟨A,act⟩ := give L.original.clear (old_path path ok) ok bid
  obtain ⟨σ,frame⟩ := L.original.shift_left rfl act
  exact ⟨other,other.launch_p frame⟩

end PStart

#print axioms PStart.not_bare
#print axioms PStart.b_paid
#print axioms PStart.repeat_at

end
end EFXNPlusFive.CommonTopMenu
