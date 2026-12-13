import EFXNPlusFive.CommonSmallRoute
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l n o : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d α β γ δ θ : G} {Y : Finset I}


namespace SmallArms

theorem Seat.single (qc : q ∉ C) (qz : q ≠ z) (qf : q ∈ F)
    (high : v i h ≤ v i q) (charge : v i z ≤ v i q) :
    Seat v C F h z i {q} := by
  refine ⟨Or.inr ⟨q,by simp [qz,qc],rfl⟩,singleton_subset_iff.mpr qf,?_,?_⟩
  · rwa [value,sum_singleton]
  rwa [value,sum_singleton]

theorem Seat.pad_pair (nn : ∀ i x, 0 ≤ v i x) (zc : z ∉ C) (dc : d ∈ C)
    (zf : z ∈ F) (df : d ∈ F) (high : v i h ≤ v i z) : Seat v C F h z i {z,d} := by
  have price : v i z ≤ value v i {z,d} := atom_le nn _ (by simp)
  exact ⟨Or.inl ⟨card_pair (show z ≠ d from fun e => zc (e.symm ▸ dc)),by simp [insert_subset,dc]⟩,
    by simp [insert_subset,zf,df], high.trans price, price⟩

theorem Seat.high_pair (nn : ∀ i x, 0 ≤ v i x) (hc : h ∈ C) (dc : d ∈ C)
    (hd : h ≠ d) (hf : h ∈ F) (df : d ∈ F) (bill : v i z ≤ value v i {h,d}) :
    Seat v C F h z i {h,d} :=
  ⟨Or.inl ⟨card_pair hd,by simp [insert_subset,hc,dc]⟩,
    by simp [insert_subset,hf,df],atom_le nn _ (by simp),bill⟩

theorem apart_pair (ab : a ≠ b) (ac : a ≠ c) (db : d ≠ b) (dc : d ≠ c) :
    Disjoint ({a,d} : Finset G) {b,c} :=
  disjoint_left.mpr (by
    intro f h1 h2
    simp only [mem_insert,mem_singleton] at h1 h2
    rcases h1 with rfl|rfl <;> tauto)
theorem apart_single (ab : a ≠ b) (ad : a ≠ d) : Disjoint ({a} : Finset G) {b,d} :=
  disjoint_singleton_left.mpr (by simp [ab,ad])


end SmallArms
open SmallArms

namespace SwapTable
variable (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
include s

theorem s_bc : b ∈ C := (s.paid.active _ (by simp)).2 s.bp
theorem s_xc : x ∈ C := (s.paid.active _ (by simp)).2 s.label
theorem s_hb : h ≠ b := fun e => (distinct s.paid).2.1
  (s.paid.unique p m _ s.bp (e ▸ s.toTwoLow.at_m))
theorem s_hx : h ≠ x := fun e => (distinct s.paid).2.2
  (s.paid.unique t m _ s.label (e ▸ s.toTwoLow.at_m))
theorem s_bx : b ≠ x := fun e => (distinct s.paid).1
  (s.paid.unique p t _ s.bp (e.symm ▸ s.label))
theorem s_pH : value v p (O p) ≤ value v p {h,b} := by
  rw [s.ab]
  exact major_pair s.trial.nn s.s_hb (s.highest.best p _ s.ac)
theorem s_tH : value v t (O t) ≤ value v t {h,x} := by
  have hold := (mono_value s.trial.nn t (subset_insert a ((O t).erase x))).trans
    (s.low t (.inl .refl)).2.le
  have split : value v t (O t) = v t x + value v t ((O t).erase x) :=
    (sum_erase_add _ _ s.label).symm.trans (add_comm _ _)
  rw [split,pair_comm h x,value,value,sum_insert (by simp [s.s_hx.symm]),sum_singleton]
  exact add_le_add le_rfl hold

/-- Both private first labels are available. This one three-way menu
also handles an exterior mounting already made by a separate selector. -/
theorem duo_exit (L : Panel v O C F p t m A)
    (ac : α ∉ C) (bc : β ∉ C) (ab : α ≠ β) (af : α ∈ F) (bf : β ∈ F)
    (hf : h ∈ F) (lf : b ∈ F) (xf : x ∈ F)
    (pa : v p h ≤ v p α) (tb : value v t (O t) ≤ v t β)
    (pra : ∀ i, i ≠ p → v i α ≤ value v i (O i))
    (prb : ∀ i, i ≠ t → v i β ≤ value v i (O i)) : False := by
  obtain ⟨pt,pm,tm⟩ := distinct s.paid
  have hh := s.highest.label
  have nn := s.trial.nn
  have ta := pra t pt.symm
  have highT := s.paid.paid t h hh
  have highM : v m h ≤ value v m {h,x} := atom_le nn _ (by simp)
  have ah : α ≠ h := fun e => ac (e.symm ▸ hh)
  have ax : α ≠ x := fun e => ac (e.symm ▸ s.s_xc)
  have al : α ≠ b := fun e => ac (e.symm ▸ s.s_bc)
  have bh : β ≠ h := fun e => bc (e.symm ▸ hh)
  have bx : β ≠ x := fun e => bc (e.symm ▸ s.s_xc)
  have bl : β ≠ b := fun e => bc (e.symm ▸ s.s_bc)
  have coa (i : I) (hi : i ∉ ({p,t,m} : Finset I)) := pra i (fun e => hi (by simp [e]))
  have cob (i : I) (hi : i ∉ ({p,t,m} : Finset I)) := prb i (fun e => hi (by simp [e]))
  have pad := Seat.pad_pair nn ac s.s_bc af lf pa
  by_cases cheap : v m α ≤ value v m {h,x}
  · exact L.close s.trial s.highest ac af coa pad
      (Seat.single bc ab.symm bf (highT.trans tb) (ta.trans tb))
      (Seat.high_pair nn hh s.s_xc s.s_hx hf xf cheap)
      (apart_single ab.symm bl).symm (apart_pair ah ax s.s_hb.symm s.s_bx) (apart_single bh bx)
  have high := highM.trans (lt_of_not_ge cheap).le
  by_cases other : v m β ≤ v m α
  · exact L.close s.trial s.highest bc bf cob
      (Seat.high_pair nn hh s.s_bc s.s_hb hf lf ((prb p pt).trans s.s_pH))
      (Seat.pad_pair nn bc s.s_xc bf xf (highT.trans tb))
      (Seat.single ac ab af high other)
      (apart_pair bh.symm s.s_hx bl.symm s.s_bx)
      (apart_single ah al).symm (apart_single ab ax).symm
  have expensive := (lt_of_not_ge other).le
  exact L.close s.trial s.highest ac af coa pad
    (Seat.high_pair nn hh s.s_xc s.s_hx hf xf (ta.trans s.s_tH))
    (Seat.single bc ab.symm bf (high.trans expensive) expensive)
    (apart_pair ah ax s.s_hb.symm s.s_bx)
    (apart_single ab.symm bl).symm (apart_single bh bx).symm

/-- Three disjoint old suffixes. The common first label β only sits
bare, and is never used as a charged label. -/
theorem trio_exit (L : Panel v O C F p t m A)
    (ac : α ∉ C) (bc : β ∉ C) (gc : γ ∉ C)
    (ab : α ≠ β) (ag : α ≠ γ) (bg : β ≠ γ)
    (af : α ∈ F) (bf : β ∈ F) (gf : γ ∈ F) (lf : b ∈ F)
    (pa : v p h ≤ v p α) (ma : v m h ≤ v m α) (tg : value v t (O t) ≤ v t γ)
    (pb : value v p (O p) ≤ v p β) (tb : value v t (O t) ≤ v t β)
    (pra : ∀ i, i ≠ p → v i α ≤ value v i (O i))
    (prg : ∀ i, i ≠ t → v i γ ≤ value v i (O i)) : False := by
  have pt := (distinct s.paid).1
  have hp := s.paid.paid p h s.highest.label
  have ht := s.paid.paid t h s.highest.label
  have bl : β ≠ b := fun e => bc (e.symm ▸ s.s_bc)
  have al : α ≠ b := fun e => ac (e.symm ▸ s.s_bc)
  have gl : γ ≠ b := fun e => gc (e.symm ▸ s.s_bc)
  by_cases cheap : v m α ≤ v m γ
  · exact L.close s.trial s.highest ac af
      (fun i hi => pra i (fun e => hi (by simp [e])))
      (Seat.pad_pair s.trial.nn ac s.s_bc af lf pa)
      (Seat.single bc ab.symm bf (ht.trans tb) ((pra t pt.symm).trans tb))
      (Seat.single gc ag.symm gf (ma.trans cheap) cheap)
      (apart_single ab.symm bl).symm (apart_single ag.symm gl).symm (by simp [bg])
  have big := (lt_of_not_ge cheap).le
  exact L.close s.trial s.highest gc gf
    (fun i hi => prg i (fun e => hi (by simp [e])))
    (Seat.single bc bg bf (hp.trans pb) ((prg p pt).trans pb))
    (Seat.pad_pair s.trial.nn gc s.s_bc gf lf (ht.trans tg))
    (Seat.single ac ag af ma big)
    (apart_single bg bl) (by simp [ab.symm]) (apart_single ag al).symm

end SwapTable
#print axioms SwapTable.duo_exit
#print axioms SwapTable.trio_exit
end EFXNPlusFive.CommonTopMenu
