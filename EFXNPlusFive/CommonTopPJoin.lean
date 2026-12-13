import EFXNPlusFive.CommonTopPRelays

/-! A maximal relay forces two actual opposite releases. The second
purchase may always be h+c, including when the first released anchor
was a. The final D-holder must have strictly gained at the old prices. -/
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

variable {R N₀ N₁ : Finset G} {l₁ l₂ : G}

namespace PFrame
variable (D : PFrame v O p t m h u g z a b x y R A σ)
include D

theorem join_h (F : Flip v C rank O p t m h u g z a b)
    (top : Peak v O p t m h u g z a b A) (hc : c ∈ R)
    (K : Award v O p t m g g (insert g R) (Grab g R c) A B σ s) (sm : σ s = m) :
    ∃ N τ, Joined v O p t m h g a x y c R A N τ := by
  have U := D.high_relay F hc K sm
  have seen := Seen.new D.state.rise K.request
  obtain ⟨_,home,first|⟨τ,r,k,E,src,which,path,bid⟩⟩ := U.fork F.toTwoLow F.outside
  · obtain ⟨N,move⟩ := first
    obtain ⟨ρ,pose⟩ := D.state.shift_right F.paid sm move
    exact (D.restore_h F.toPStart top hc pose home seen U.source_price
      move.better.rise move.improved).elim
  obtain ⟨N,move⟩ := give E.state.clear path (away_forward src.1 path) bid
  have gain := K.step.better.trans move.better
  rcases which with rp|rm
  · obtain ⟨ρ,pose⟩ := E.state.shift_left rp move
    have released := E.phome.source E.state.home src (E.state.left rp)
    exact ⟨N,ρ,pose,gain,U.source_price.up gain.rise,released.up move.better.rise⟩
  obtain ⟨ρ,pose⟩ := E.state.shift_right F.paid rm move
  obtain ⟨i,inc⟩ := K.step.improved
  exact (D.restore_h F.toPStart top hc pose home seen U.source_price gain.rise
    ⟨i,inc.trans_le (move.better.rise i)⟩).elim

theorem join_a (F : Flip v C rank O p t m h u g z a b)
    (top : Peak v O p t m h u g z a b A) (hc : c ∈ R)
    (K : Award v O p t m g g (insert g R) (Grab g R c) A B σ s) (sp : σ s = p) :
    ∃ N τ, Joined v O p t m h g a x y c R A N τ := by
  have U := D.low_relay F hc K sp
  have seen := Seen.new D.state.rise K.request
  obtain ⟨bad,home,first|⟨τ,r,k,E,src,which,path,bid⟩⟩ := U.fork F.toTwoLow F.outside
  · obtain ⟨N,move⟩ := first
    obtain ⟨ρ,pose⟩ := D.state.shift_left sp move
    exact (D.restore_a F.toPStart top hc pose home seen bad move.better.rise move.improved).elim
  have off := away_forward src.1 path
  rcases which with rp|rm
  · have instead := bid.trans_le (major_pair F.trial.nn (F.pads (D.fan.sub hc)).2.1
      (F.highest.best k a (F.pc F.ap)))
    obtain ⟨N,move⟩ := give E.state.clear path off instead
    obtain ⟨ρ,pose⟩ := E.state.shift_left rp move
    have gain := K.step.better.trans move.better
    have released := E.phome.source E.state.home src (E.state.left rp)
    exact ⟨N,ρ,pose,gain,released.up move.better.rise,U.source_price.up gain.rise⟩
  obtain ⟨N,move⟩ := give E.state.clear path off bid
  obtain ⟨ρ,pose⟩ := E.state.shift_right F.paid rm move
  obtain ⟨i,inc⟩ := K.step.improved
  exact (D.restore_a F.toPStart top hc (F.rotate pose) home seen bad
    (K.step.better.trans move.better).rise ⟨i,inc.trans_le (move.better.rise i)⟩).elim

theorem joined (F : Flip v C rank O p t m h u g z a b)
    (top : Peak v O p t m h u g z a b A) :
    ∃ c ∈ R, ∃ N τ, Joined v O p t m h g a x y c R A N τ := by
  obtain ⟨c,hc,B,s,K⟩ := D.offer F
  exact ⟨c,hc,K.which.elim (D.join_a F top hc K) (D.join_h F top hc K)⟩

theorem final_parts (F : Flip v C rank O p t m h u g z a b) (hc : c ∈ R) :
    Parts C {h,c} {a,y,x} (Grab g R c) := by
  have S := F.fan_parts D.fan
  rw [← grab_pool hc] at S
  have K := S.release (D.grab_fresh F.toPStart hc)
  rw [show (insert c {h,x} : Finset G) = insert x {h,c} by
    ext l;simp only [mem_insert,mem_singleton];tauto] at K
  have xc : x ≠ c := fun e => D.fan.out_x (e ▸ hc)
  have rearr : ({a,y,x} : Finset G) = insert x {a,y} := by
    ext l;simp only [mem_insert,mem_singleton];tauto
  rw [rearr]
  exact K.back (by simp [xc,(F.pads D.fan.xp).2.1.symm])

theorem final_guard (F : Flip v C rank O p t m h u g z a b)
    (Z : Joined v O p t m h g a x y c R A B τ) : Early.Guarded v B {a,y,x} := by
  have pay (l : G) (lc : l ∈ C) : Whole v B {l,x} :=
    fun i => (major_pair F.trial.nn (F.pads D.fan.xp).2.1
      (F.highest.best i l lc)).trans (Z.hx i)
  rw [show ({a,y,x} : Finset G) = insert x {a,y} by
    ext l;simp only [mem_insert,mem_singleton];tauto]
  exact Whole.pad F.trial.nn (F.pt_ne F.ap D.fan.yt) Z.ay
    (pay a (F.pc F.ap)) (pay y (F.tc D.fan.yt))

theorem final_ticket (F : Flip v C rank O p t m h u g z a b)
    (hc : c ∈ R) : Early.Guarded v A (Grab g R c) := by
  intro i j hj
  have two : ((Grab g R c).erase j).card = 2 := by
    rw [card_erase_of_mem hj,D.grab_three F.toPStart hc]
  obtain ⟨l,w,_,eq⟩ := card_eq_two.mp two
  have sub := (erase_subset j (Grab g R c)).trans (insert_subset_insert g (erase_subset c R))
  rw [eq] at sub ⊢
  exact D.team_free F.toPStart (sub (by simp)) (sub (by simp)) i

theorem final_gain (F : Flip v C rank O p t m h u g z a b)
    (Z : Joined v O p t m h g a x y c R A B τ) :
    value v (τ.symm m) (A (τ.symm m)) < value v (τ.symm m) (Grab g R c) := by
  have got := Z.state.right F.paid (τ.apply_symm_apply m)
  rcases Z.gain (τ.symm m) with eq|lt
  · have old : g ∈ A (τ.symm m) := by rw [← eq,got];simp [Grab]
    by_cases ip : σ (τ.symm m) = p
    · rw [D.state.left ip] at old
      simp [F.ag.symm,(F.tg D.fan.yt).symm] at old
    by_cases im : σ (τ.symm m) = m
    · rw [D.state.right F.paid im] at old
      simp [F.toTwoLow.hg.symm,(F.pads D.fan.xp).2.2.2.symm] at old
    rw [D.state.aside ip im] at old
    exact (F.toTwoLow.spare.free _ old).elim
  rwa [got] at lt

end PFrame

#print axioms PFrame.joined
#print axioms PFrame.final_gain

end
end EFXNPlusFive.CommonTopMenu
