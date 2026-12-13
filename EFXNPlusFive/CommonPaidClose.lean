import EFXNPlusFive.CommonPaidMenu

/-!
# Outside the t cone, a mixed demand cannot occur [1482]

For a positive chain the first bare receipt supplies m. At chain
length zero the incumbent remount is itself a source: the p-last
comparison excludes every strict non-p buyer. The ordinary pad menu
then forces an expensive physical E head at m, with a well-defined
remaining atom for p.
-/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P H : Finset G} {B : I → Finset G}
  {h u g c e w x : G} {p t m i : I} {rank : I → ℕ} {σ : Equiv.Perm I}

namespace Remount
variable (s : Remount v C rank B p t m h u g c e σ)
include s

theorem moving (pos : σ p ≠ p) : False := by
  obtain ⟨pt,pm,tm⟩ := distinct s.paid
  have src : SideSource v B t m (hold B p c u σ) p := by
    intro j _
    by_cases jp : j = p
    · rw [jp]
    rw [hold,seated_off pos]
    exact (s.private_price pos _ jp).trans (s.chosen.gain _)
  obtain ⟨tm',gm,_⟩ := s.pure_pressure s.root pos src
  have parts : Parts C {c,u} (insert g (B t)) {h,e} :=
    (slide (s.parts (z:=g) (y:=e) (.inr ⟨rfl,rfl⟩)).swap
      (by simp [s.hg.symm,(s.off_g s.other).symm])).swap
  let ρ := (Equiv.swap p m).trans σ
  let D := board B p t m {c,u} (insert g (B t)) {h,e}
  apply s.finish_menu parts (card_pair (s.off_u s.carried)) (card_pair (s.off_top s.other)) ρ
  have toM : ρ p = m := by simp [ρ,s.fix_m]
  have toP : ρ m = σ p := by simp [ρ]
  have atM : D m = {h,e} := by simp [D,board,pm.symm,tm.symm]
  have first : D (σ p) = hold B p c u σ p := by
    have hp := s.chosen.stays p s.root
    rw [hold,seated_off pos]
    simp only [D,board,ite_eq_right pos,ite_eq_right hp.not_t,ite_eq_right hp.not_m]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · change _ ≤ value v p (D (ρ p))
    rw [toM,atM]
    exact s.p_arm s.other
  · change _ ≤ value v m (D (ρ m))
    rw [toP,first]
    exact max_le tm'.le gm.le
  intro i ip im
  change _ ≤ value v i (D (ρ i))
  rw [show ρ i = σ i from congrArg σ (Equiv.swap_apply_of_ne_of_ne ip im)]
  by_cases slot : σ i = p
  · simp [D,board,hold,seated,swapIn,slot]
  have off : σ i ≠ m := fun eq => im (σ.injective (eq.trans s.fix_m.symm))
  rw [hold,seated_off slot]
  by_cases it : σ i = t
  · rw [it,show D t = insert g (B t) by simp [D,board,pt.symm]]
    exact mono_value s.trial.nn i (subset_insert _ _)
  simp [D,board,slot,it,off]

theorem unchanged (stay : σ p = p) (ip : i ≠ p) : hold B p c u σ i = B i := by
  have fix : σ i = i := by_contra fun move => (s.chosen.chain s.trial.clear ip move).1 stay
  rw [hold,seated_off (fun e => ip (fix.symm.trans e)),fix]

theorem stationary_source (stay : σ p = p) : SideSource v B t m (hold B p c u σ) p := by
  intro i hi
  by_cases ip : i = p
  · rw [ip]
  apply le_of_not_gt
  intro bid
  rw [s.unchanged stay ip,hold,seated_at stay] at bid
  obtain ⟨ρ,path⟩ := Quartet.route s.trial.clear (s.path hi)
  have new : Mount v B p (Side v B t m) (Ticket B p u) {c,u} ρ := by
    refine ⟨s.chosen.ok,?_,?_⟩
    · intro j out
      by_contra move
      exact out (hi.closed (path.along j move).2)
    intro j
    by_cases ji : j = i
    · subst j
      exact .inr (by rwa [seated_at path.endslot])
    have jp : ρ j ≠ p := fun e => ji (ρ.injective (e.trans path.endslot.symm))
    rcases path.loose j ji with e|edge
    · exact .inl ⟨e,fun eq => jp (e.trans eq)⟩
    exact .inr (by rw [seated_off jp];exact edge)
  apply s.chosen.forbid new
  · intro j jp
    rw [show seated B p {c,u} σ j = B j from s.unchanged stay jp]
    exact new.gain j
  exact ⟨i,by rwa [show seated B p {c,u} σ i = B i from s.unchanged stay ip,seated_at path.endslot]⟩

theorem stationary (stay : σ p = p) : False := by
  obtain ⟨pt,pm,tm⟩ := distinct s.paid
  have large := (s.active_pad s.root stay (s.stationary_source stay)).pressure rfl
  have slot : insert e (hold B p c u σ p) = insert u (B p) := by
    rw [hold,seated_at stay,s.arms]
    ext a;simp only [mem_insert,mem_singleton];tauto
  rw [slot] at large
  obtain ⟨w,hw,high⟩ := large
  let E := insert u (B p)
  let K := E.erase w
  have nu : u ∉ B p := fun hp => (s.off_u hp) rfl
  have card : K.card = 2 := by
    change ((insert u (B p)).erase w).card = 2
    rw [card_erase_of_mem hw,card_insert_of_notMem nu,s.pair]
  have nw : w ∉ K := notMem_erase w E
  have wh : w ≠ h := fun eq => s.pad_parts.ph w hw (by simp [eq])
  have start : Parts C E (insert g (B t)) {h} := by
    have initial := s.pad_parts
    rw [pair_comm h g] at initial
    exact (slide initial.swap (by simp [s.hg.symm])).swap
  have base : Parts C (insert w K) (insert g (B t)) {h} := by
    rw [show insert w K = E from insert_erase hw]
    exact start
  have parts := (base.swap.release nw).swap
  rw [pair_comm w h] at parts
  apply s.finish_menu parts (card_pair wh.symm) card (Equiv.refl I)
  simp only [Equiv.refl_apply]
  refine ⟨?_,?_,?_⟩
  · simpa [board] using s.p_menu stay hw
  · simpa [board,pm.symm,tm.symm,K,E] using high.le
  intro i ip im
  rw [s.unchanged stay ip]
  by_cases it : i = t
  · subst i
    simpa [board,pt.symm] using mono_value s.trial.nn t (subset_insert g (B t))
  simp [board,ip,im,it]

theorem impossible : False := by
  by_cases stay : σ p = p
  · exact s.stationary stay
  exact s.moving stay

end Remount

theorem Outside.mixed_paid (s : Outside v C rank B p t m h u g) :
    ∀ i x, x ∈ B p → value v i {x,u} ≤ value v i (B i) := by
  intro i x hx
  apply le_of_not_gt
  intro bid
  obtain ⟨_,_,_,start⟩ := s.select hx bid
  exact start.impossible

theorem mixed_paid_outside (s : TwoLow v C rank B p t m h u g) (out : ¬ Home v B t m) :
    ∀ i x, x ∈ B p → value v i {x,u} ≤ value v i (B i) :=
  (show Outside v C rank B p t m h u g from ⟨s,out⟩).mixed_paid

#print axioms mixed_paid_outside
end EFXNPlusFive.CommonOutside
