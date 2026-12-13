import EFXNPlusFive.CommonTopPPrices

/-! The five movable pads at the p-origin crossing. Only the high
anchor may consume b or u; the other anchor has a true T pad. -/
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

structure Fan (T : Finset G) (u b x y : G) (R : Finset G) : Prop where
  all : insert u (insert b T) = insert x (insert y R)
  yt : y ∈ T
  xy : x ≠ y
  out_x : x ∉ R
  out_y : y ∉ R
  three : R.card = 3

namespace Fan
variable (D : Fan T u b x y R)
include D

omit [Fintype I] [Fintype G] in
theorem xp : x ∈ insert u (insert b T) := by rw [D.all];simp

omit [Fintype I] [Fintype G] in
theorem sub : R ⊆ insert u (insert b T) := by
  rw [D.all];exact (subset_insert ..).trans (subset_insert ..)

omit [Fintype I] [Fintype G] in
theorem turn_h (hc : c ∈ R) : Fan T u b c y (insert x (R.erase c)) := by
  have xc : x ≠ c := fun e => D.out_x (e ▸ hc)
  refine ⟨?_,D.yt,fun e => D.out_y (e ▸ hc),?_,?_,?_⟩
  · rw [D.all,insert_comm c y,insert_comm c x,insert_erase hc,insert_comm y x]
  · simp [xc.symm]
  · simp [D.xy.symm,D.out_y]
  rw [card_insert_of_notMem (show x ∉ R.erase c by simp [D.out_x]),
    card_erase_of_mem hc,D.three]

omit [Fintype I] [Fintype G] in
theorem turn_a (hc : c ∈ R) (ct : c ∈ T) : Fan T u b x c (insert y (R.erase c)) := by
  have yc : y ≠ c := fun e => D.out_y (e ▸ hc)
  refine ⟨?_,ct,fun e => D.out_x (e ▸ hc),?_,?_,?_⟩
  · rw [D.all,insert_comm c y,insert_erase hc]
  · simp [D.xy,D.out_x]
  · simp [yc.symm]
  rw [card_insert_of_notMem (show y ∉ R.erase c by simp [D.out_y]),
    card_erase_of_mem hc,D.three]

end Fan

namespace PStart
variable (F : PStart v C rank O p t m h u g z a b)
include F

theorem first_fan : Fan (O t) u b u z (insert b ((O t).erase z)) := by
  refine ⟨by rw [insert_comm z b,insert_erase F.zt],F.zt,(F.tu F.zt).symm,?_,?_,?_⟩
  · simp [F.bu.symm,F.toTwoLow.off_u]
  · simp [(F.pt_ne F.bp F.zt).symm]
  rw [card_insert_of_notMem (show b ∉ (O t).erase z by simp [F.not_b]),
    card_erase_of_mem F.zt,F.triple]

theorem pads (hx : x ∈ insert u (insert b (O t))) :
    x ∈ C ∧ h ≠ x ∧ a ≠ x ∧ x ≠ g := by
  have L := F.toTwoLow
  rcases mem_insert.mp hx with eq|hx
  · subst x;exact ⟨F.uc,L.hu,F.au F.ap,F.ug⟩
  rcases mem_insert.mp hx with eq|ht
  · subst x;exact ⟨F.pc F.bp,fun e => (distinct F.paid).2.1
      (F.paid.unique p m _ F.bp (e ▸ L.at_m)),F.ab,F.bg⟩
  exact ⟨F.tc ht,L.not_top ht,F.pt_ne F.ap ht,F.tg ht⟩

theorem fan_parts (D : Fan (O t) u b x y R) :
    Parts C {a,y} (insert g R) {h,x} := by
  have ah : a ≠ h := fun e => (distinct F.paid).2.1
    (F.paid.unique p m _ F.ap (e ▸ F.toTwoLow.at_m))
  obtain ⟨_,_,ax,xg⟩ := F.pads D.xp
  have ag := F.ag
  have ahold : a ∉ R := fun e => (F.pads (D.sub e)).2.2.1 rfl
  have hhold : h ∉ R := fun e => (F.pads (D.sub e)).2.1 rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro l
    have eq : C = insert h (insert a (insert g (insert u (insert b (O t))))) := by
      ext j
      rw [F.toTwoLow.pad_parts.cover,F.pp]
      simp only [mem_insert,mem_singleton]
      tauto
    rw [eq,D.all]
    simp only [mem_insert,mem_singleton]
    tauto
  · intro l hl
    rcases mem_insert.mp hl with e|e
    · rw [e];simp [ag,ahold]
    rw [mem_singleton.mp e];simp [F.tg D.yt,D.out_y]
  · intro l hl
    rcases mem_insert.mp hl with e|e
    · rw [e];simp [ah,ax]
    rw [mem_singleton.mp e];simp [(F.toTwoLow.not_top D.yt).symm,D.xy.symm]
  intro l hl hh
  rcases mem_insert.mp hh with e|e
  · rw [e] at hl;simp [F.toTwoLow.hg,hhold] at hl
  rw [mem_singleton.mp e] at hl;simp [xg,D.out_x] at hl

theorem four (D : Fan (O t) u b x y R) : (insert g R).card = 4 := by
  rw [card_insert_of_notMem (show g ∉ R from fun h' => (F.pads (D.sub h')).2.2.2 rfl),
    D.three]

theorem budget (D : Fan (O t) u b x y R) :
    v t u + (v t b + value v t (O t)) = v t x + (v t y + value v t R) := by
  have total := congrArg (value v t) D.all
  simpa only [value,sum_insert (show u ∉ insert b (O t) by
      simp [F.bu.symm,F.toTwoLow.off_u]),sum_insert F.not_b,
    sum_insert (show x ∉ insert y R by simp [D.xy,D.out_x]),sum_insert D.out_y] using total

end PStart

#print axioms Fan.turn_h
#print axioms PStart.fan_parts
#print axioms PStart.budget

end
end EFXNPlusFive.CommonTopMenu
