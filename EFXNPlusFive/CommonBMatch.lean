import EFXNPlusFive.CommonBPaths

/-! The two complementary pairs left by the two suffixes. The old
singletons x and y are still physical singletons, at newly named rows.
If either is paid everywhere a fourth pair can actually be installed. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


abbrev BTrip (O : I → Finset G) (p t m : I) (h u g a b z : G) (σ : Equiv.Perm I) :=
  fun l => board O p t m {b,u} {a,g} {h,z} (σ l)

namespace BStarts
variable (D : BStarts v C rank O p t m h u g a b i j r s x y)
include D

theorem clean (hz : z ∈ O t) : Patch C {b,u} {a,g} {h,z} := by
  obtain ⟨pt,pm,tm⟩ := distinct D.paid
  have ag : a ≠ g := fun e => D.toTwoLow.spare.free p (e ▸ D.ap)
  have bg : b ≠ g := fun e => D.toTwoLow.spare.free p (e ▸ D.bp)
  have ug : u ≠ g := fun e => D.toTwoLow.spare.free m (e ▸ D.toTwoLow.at_u)
  have zg : z ≠ g := fun e => D.toTwoLow.spare.free t (e ▸ hz)
  have ah : a ≠ h := fun e => pm (D.paid.unique p m h (e ▸ D.ap) D.toTwoLow.at_m)
  have bh : b ≠ h := fun e => pm (D.paid.unique p m h (e ▸ D.bp) D.toTwoLow.at_m)
  have au : a ≠ u := fun e => pm (D.paid.unique p m u (e ▸ D.ap) D.toTwoLow.at_u)
  have bu : b ≠ u := fun e => pm (D.paid.unique p m u (e ▸ D.bp) D.toTwoLow.at_u)
  have az : a ≠ z := fun e => pt (D.paid.unique p t z (e ▸ D.ap) hz)
  have bz : b ≠ z := fun e => pt (D.paid.unique p t z (e ▸ D.bp) hz)
  have zu : z ≠ u := fun e => tm (D.paid.unique t m u (e ▸ hz) D.toTwoLow.at_u)
  refine ⟨⟨(card_pair bu).ge,insert_subset (D.pcore D.bp) (singleton_subset_iff.mpr D.ucore)⟩,
    ⟨(card_pair ag).ge,insert_subset (D.pcore D.ap) (singleton_subset_iff.mpr D.toTwoLow.spare.mem)⟩,
    ⟨(card_pair (D.not_top hz)).ge,insert_subset D.highest.label
      (singleton_subset_iff.mpr (D.tcore hz))⟩,?_,?_,?_⟩
  · simp [D.ab.symm,bg,au.symm,ug]
  · simp [bh,bz,D.toTwoLow.hu.symm,zu.symm]
  simp [ah,az,D.toTwoLow.hg.symm,zg.symm]

theorem spare_in (hz : z ∈ O t) (σ : Equiv.Perm I) :
    ∃ q ∈ C, ∀ l, q ∉ BTrip O p t m h u g a b z σ l := by
  have nonempty : ((O t).erase z).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hz,D.triple];decide)
  obtain ⟨q,hq⟩ := nonempty
  obtain ⟨qz,qt⟩ := mem_erase.mp hq
  have offp : q ∉ O p := fun e => (distinct D.paid).1 (D.paid.unique _ _ _ e qt)
  have offm : q ∉ O m := fun e => (distinct D.paid).2.2 (D.paid.unique _ _ _ qt e)
  have qa : q ≠ a := fun e => offp (e.symm ▸ D.ap)
  have qb : q ≠ b := fun e => offp (e.symm ▸ D.bp)
  have qg : q ≠ g := fun e => D.toTwoLow.spare.free t (e ▸ qt)
  have qh : q ≠ h := fun e => offm (e.symm ▸ D.toTwoLow.at_m)
  have qu : q ≠ u := fun e => offm (e.symm ▸ D.toTwoLow.at_u)
  refine ⟨q,D.tcore qt,?_⟩
  intro l
  unfold BTrip board
  split
  · simp [qb,qu]
  split
  · simp [qa,qg]
  split
  · simp [qh,qz]
  exact fun e => (show σ l ≠ t by assumption) (D.paid.unique _ _ _ e qt)

theorem no_price (hz : z ∈ O t) (σ : Equiv.Perm I)
    (high : ∀ l, v l h ≤ value v l (BTrip O p t m h u g a b z σ l))
    (bare : BTrip O p t m h u g a b z σ k = {q})
    (paid : ∀ l, v l q ≤ value v l (BTrip O p t m h u g a b z σ l)) : False := by
  obtain ⟨P,base⟩ := (D.clean hz).paid_board D.trial.nn D.paid D.highest σ
    (fun l => ⟨high l,D.central (high l) (D.pcore D.bp) D.ucore,
      D.central (high l) (D.pcore D.ap) D.toTwoLow.spare.mem,
      D.central (high l) D.highest.label (D.tcore hz)⟩)
  have pairs (l : I) (hl : l ∈ P) :
      (BTrip O p t m h u g a b z σ l).card = 2 := by
    apply le_antisymm _ (base.active _ hl).1
    unfold board
    split
    · exact cost_two _ _
    split
    · exact cost_two _ _
    split
    · exact cost_two _ _
    next hn =>
      have off : σ l ∉ ({p,t,m} : Finset I) := by
        simp only [mem_insert,mem_singleton,not_or];exact ⟨by assumption,by assumption,hn⟩
      obtain ⟨_,_,eq⟩ := D.paid.bare _ off
      rw [eq,card_singleton];decide
  have outside : k ∉ P := by
    intro hk
    have num := pairs k hk
    rw [bare,card_singleton] at num
    contradiction
  obtain ⟨d,dc,free⟩ := D.spare_in hz σ
  have src (l : I) : value v l (BTrip O p t m h u g a b z σ k) ≤
      value v l (BTrip O p t m h u g a b z σ l) := by
    rw [bare];simpa only [value,sum_singleton] using paid l
  obtain ⟨_,_,_,result⟩ := base.bare_exit_of_three_pairs D.trial.nn pairs dc free outside src
  exact D.trial.no4 ⟨_,_,_,result⟩

theorem current (_hz : z ∈ O t) :
    ∃ σ : Equiv.Perm I, let Q := BTrip O p t m h u g a b z σ
        Q p = {x} ∧ Q t = {y} ∧ Q m = {h,z} ∧
        ∀ l, l ∉ ({p,t,m} : Finset I) → value v l (O l) ≤ value v l (Q l) := by
  obtain ⟨σ,F,_⟩ := D.routes
  let τ := σ.trans ((Equiv.swap p r).trans (Equiv.swap t s))
  obtain ⟨pt,pm,tm⟩ := distinct D.paid
  have hr := D.bare D.side
  have hs := D.free_s
  simp only [mem_insert,mem_singleton,not_or] at hr hs
  obtain ⟨rp,rt,rm⟩ := hr
  obtain ⟨sp,st,sm⟩ := hs
  have flip (l : I) : τ l = Equiv.swap t s (Equiv.swap p r (σ l)) := rfl
  refine ⟨τ,?_,?_,?_,?_⟩
  · simp only [BTrip,flip,F.fp,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne rt D.sr.symm,board,ite_eq_right rp,ite_eq_right rt,
      ite_eq_right rm,D.sx]
  · simp only [BTrip,flip,F.ft,Equiv.swap_apply_of_ne_of_ne pt.symm (Ne.symm rt),
      Equiv.swap_apply_left,board,ite_eq_right sp,ite_eq_right st,ite_eq_right sm,D.sy]
  · simp only [BTrip,flip,F.fm,Equiv.swap_apply_of_ne_of_ne pm.symm (Ne.symm rm),
      Equiv.swap_apply_of_ne_of_ne tm.symm (Ne.symm sm),board,ite_eq_right pm.symm,
      ite_eq_right tm.symm,ite_true]
  intro l hl
  apply (F.gain _ hl).trans
  have off := F.other hl
  simp only [mem_insert,mem_singleton,not_or] at off
  obtain ⟨lp,lt,lm⟩ := off
  by_cases eq : σ l = r
  · simp [BTrip,flip,eq,swapIn,D.sr.symm,Equiv.swap_apply_of_ne_of_ne pt (Ne.symm sp),board]
  by_cases eq' : σ l = s
  · simp [BTrip,flip,eq',Equiv.swap_apply_of_ne_of_ne sp D.sr,board,pt.symm]
  simp [BTrip,flip,swapIn,eq,eq',Equiv.swap_apply_of_ne_of_ne lp eq,
    Equiv.swap_apply_of_ne_of_ne lt eq',board,lp,lt,lm]

end BStarts
#print axioms BStarts.no_price
#print axioms BStarts.current
end
end EFXNPlusFive.CommonTopMenu

