import EFXNPlusFive.CommonTopRetained

/-! [1021] The unique exterior origin of a strict arm complaint, using only the paid heads of the untouched M. -/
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

namespace InnerStart
variable (F : InnerStart v C rank O p t m h u g z a b)
include F

theorem request (D : Pose v O p t m (Ticket O t g z) (O m) A σ) :
    ∃ x ∈ O p, ¬ Whole v A {x,z} := by
  by_contra bad
  have paid (x) (xp : x ∈ O p) : Whole v A {x,z} := by_contra (fun no => bad ⟨x,xp,no⟩)
  have guard : Early.Guarded v A (insert z (O p)) := fun i =>
    pad_heads F.trial.nn F.pair ((F.psource i).trans (D.rise i)) (fun x hx => paid x hx i)
  have screen : Early.Guarded v O (O m) := fun i => F.paid.efx i m
  have start : Seen v O (insert z (O p)) := ⟨p,mono_value F.trial.nn p (subset_insert ..)⟩
  have Z := D.terminal F.trial.nn F.paid F.parts F.guard screen guard start
  have old (i j) (jt : j ≠ t) :
      Heads v i (Function.update A t (insert z (O p)) j) (value v i (O i)) := by
    rw [Function.update_of_ne jt]
    exact D.old_heads F.paid F.guard screen j jt i
  exact F.toTwoLow.retained_trident D.home Z (D.trident F.paid _).swap old F.thigh
    (fun no => (no rfl).elim)

theorem strict_X (D : Pose v O p t m (Ticket O t g z) (O m) A σ)
    (ha : x ∈ O p) (bid : value v k (A k) < value v k {x,z}) :
    value v k (A k) < value v k {h,z} ∧ ¬ Home v O t k :=
  ⟨bid.trans_le (major_pair F.trial.nn (F.toTwoLow.not_top F.zt)
    (F.highest.best k x (F.pc ha))),
    fun hk => ((F.mz ha D).at_home D.home k hk).not_gt bid⟩

theorem E_above (D : Pose v O p t m (Ticket O t g z) (O m) A σ)
    (ha : x ∈ O p) (bid : value v k (A k) < value v k {x,z}) :
    ∃ y ∈ insert u (O p), max (value v t {h,z}) (value v t (Ticket O t g z)) <
      value v t ((insert u (O p)).erase y) := by
  obtain ⟨strict,off⟩ := F.strict_X D ha bid
  obtain ⟨_,buy⟩ := F.strict
  exact F.toTwoLow.high_E F.mixed F.zt buy ((D.rise k).trans_lt strict) off

theorem not_bare (D : Pose v O p t m (Ticket O t g z) (O m) A σ)
    (cx : x ∈ O p) (src : OuterSource v O t A s) (np : σ s ≠ p) (nm : σ s ≠ m)
    (act : Slide v O t A B s {x,z}) : False := by
  obtain ⟨y,xy,pp⟩ := split_pair F.pair cx
  have cy : y ∈ O p := by rw [pp];simp
  have S : Parts C (Ticket O t g z) (insert y {x,z}) (O m) := by
    have cut := F.parts
    rw [pp,show (insert z {x,y} : Finset G) = insert y {x,z} by
      ext l;simp only [mem_insert,mem_singleton];tauto] at cut
    exact cut
  have fresh : y ∉ ({x,z} : Finset G) := by simp [xy.symm,F.pt_ne cy F.zt]
  obtain ⟨q,k,e,r,eq,out,Z,K,old⟩ := D.bare_terminal F.trial.nn F.paid S fresh
    F.guard (fun i => F.paid.efx i m) (F.toTwoLow.pair_guarded (F.pc cx) F.zc)
      src np nm act
  exact F.toTwoLow.retained_trident (act.rest D.home) Z K old F.thigh
    (fun _ => Heads.raise (F.toTwoLow.at_high (F.pc cx) F.zc t) F.thigh)

theorem from_ticket (D : Pose v O p t m (Ticket O t g z) (O m) A σ)
    (cx : x ∈ O p) (bad : ¬ Whole v A {x,z}) :
    ∃ B τ, Pose v O p t m {x,z} (O m) B τ ∧ Whole v B (Ticket O t g z) ∧ Rise v A B := by
  obtain ⟨s,_,B,src,_,_,act⟩ := launch D.clear ((F.mz cx D).at_home D.home) bad
  have nm : σ s ≠ m := F.toTwoLow.no_M_origin D src.1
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

end InnerStart

#print axioms InnerStart.request
#print axioms InnerStart.not_bare
#print axioms InnerStart.launch_p

end
end EFXNPlusFive.CommonTopMenu
