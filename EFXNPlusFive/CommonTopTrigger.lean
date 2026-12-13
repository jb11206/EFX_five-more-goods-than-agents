import EFXNPlusFive.CommonTopWindow

/-! A departure leaves P+y with a real mixed payment failure. The
omitted label y must be a second T arm, not u, g, or a guarded
former h-pad. The remaining low triple contains g and u. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {s : I} {Q J : Finset G} {q y w l : G}

namespace Departure
variable (D : Departure v C O p t m h u g z x y J A σ)
include D

omit [Fintype I] [Fintype G] in
theorem xu : x ∈ insert u (insert g (O t)) := by simp [D.xt]

omit [Fintype I] [Fintype G] in
theorem yc : y ∈ C := D.physical.core_middle (mem_insert_self _ _)

omit [Fintype I] [Fintype G] in
theorem ne (ha : a ∈ O p) : a ≠ y := fun e => D.fresh (e ▸ ha)

theorem heads (F : FiveLow v C rank O p t m h u g) :
    Early.Guarded v O J ∧ Heads v t J (value v t (O p)) := F.cheap D.low D.three

theorem trigger (F : FiveLow v C rank O p t m h u g) :
    ∃ a ∈ O p, ¬ Whole v A {a,y} := by
  by_contra none
  push Not at none
  apply F.toTwoLow.no_p_pad D.state D.physical (D.heads F).1 (F.h_guard D.xu)
    (D.heads F).2 (Heads.raise (F.h_head D.xu) F.high)
  exact fun i => pad_heads F.trial.nn F.pair ((F.psource i).trans (D.state.rise i))
    (fun a ha => none a ha i)

theorem unguarded (F : FiveLow v C rank O p t m h u g) :
    ¬ Whole v A {h,y} := by
  intro all
  exact F.toTwoLow.no_p_pad D.state D.physical (D.heads F).1 (F.h_guard D.xu)
    (D.heads F).2 (Heads.raise (F.h_head D.xu) F.high)
    (F.toTwoLow.p_pad D.state.rise (F.off D.yu) all)

theorem home_mixed (F : FiveLow v C rank O p t m h u g) (ha : a ∈ O p) :
    HomeGuard v O t {a,y} := by
  have both : ({a,y} : Finset G) ⊆ insert y (O p) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|eq
    · exact mem_insert_of_mem ha
    exact mem_insert.mpr (Or.inl (mem_singleton.mp eq))
  have patch := D.physical.into (by rw [D.three];decide)
    (card_pair (D.ne ha)).ge (card_pair (F.off D.xu)).ge both
  have ac := (F.toTwoLow.paid.active p (by simp)).2 ha
  exact D.state.house F.trial.toSelected patch (D.heads F).1
    (F.toTwoLow.pair_guarded ac D.yc) (F.h_guard D.xu)

theorem second (F : FiveLow v C rank O p t m h u g) (msrc : Source v O m) :
    y ∈ O t ∧ y ≠ z := by
  have yu : y ≠ u := by
    intro eq
    have pay : Whole v O {h,y} := by rw [eq,← F.topPair];exact msrc
    exact D.unguarded F (pay.up D.state.rise)
  have yg : y ≠ g := by
    intro eq
    obtain ⟨a,ha,i,path,_,_,buy,_⟩ := F.toTwoLow.layout.low_sources.2.2
    exact (D.home_mixed F ha i path).not_gt (by rwa [eq])
  refine ⟨by simpa [yu,yg] using D.yu,?_⟩
  intro eq
  rcases D.history with hx|guard
  · exact D.yx (eq.trans hx.symm)
  exact D.unguarded F (by rwa [eq])

theorem partition (F : FiveLow v C rank O p t m h u g) :
    ∀ l, l ∈ J ↔ l ∈ insert u (insert g (O t)) ∧ l ≠ x ∧ l ≠ y := by
  intro l
  constructor
  · intro hl
    exact ⟨D.low hl,fun eq => D.physical.ph _ hl (by simp [eq]),
      fun eq => D.physical.pt _ hl (by simp [eq])⟩
  rintro ⟨hl,nx,ny⟩
  have cx := F.toTwoLow.U_core hl
  rcases (D.physical.cover l).mp cx with hj|hy|hh
  · exact hj
  · have pl := (mem_insert.mp hy).resolve_left ny
    exact (F.toTwoLow.five_parts D.xu).pt _ pl (mem_erase.mpr ⟨nx,hl⟩) |>.elim
  rcases mem_insert.mp hh with he|he
  · exact (F.off hl he.symm).elim
  exact (nx (mem_singleton.mp he)).elim

theorem low_form (F : FiveLow v C rank O p t m h u g) (msrc : Source v O m) (zt : z ∈ O t) :
    ∃ w, w ≠ x ∧ w ≠ y ∧ O t = {x,y,w} ∧ J = {w,g,u} ∧
      (x = z ∨ (w = z ∧ Whole v A {h,z})) := by
  obtain ⟨yt,yz⟩ := D.second F msrc
  have yin : y ∈ (O t).erase x := mem_erase.mpr ⟨D.yx,yt⟩
  obtain ⟨w,eq⟩ := card_eq_one.mp (show (((O t).erase x).erase y).card = 1 by
    rw [card_erase_of_mem yin,card_erase_of_mem D.xt,F.triple])
  have wt : w ∈ ((O t).erase x).erase y := by rw [eq];simp
  obtain ⟨wy,wt⟩ := mem_erase.mp wt
  obtain ⟨wx,_⟩ := mem_erase.mp wt
  have tform : O t = {x,y,w} := by rw [← eq,insert_erase yin,insert_erase D.xt]
  have gx : g ≠ x := fun e => F.toTwoLow.spare.free t (e.symm ▸ D.xt)
  have gy : g ≠ y := fun e => F.toTwoLow.spare.free t (e.symm ▸ yt)
  have ux : u ≠ x := fun e => F.toTwoLow.off_u (e.symm ▸ D.xt)
  have uy : u ≠ y := fun e => F.toTwoLow.off_u (e.symm ▸ yt)
  have jform : J = {w,g,u} := by
    ext l
    rw [D.partition F,tform]
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro ⟨h',nx,ny⟩;tauto
    rintro (rfl|rfl|rfl) <;> simp [wx,wy,gx,gy,ux,uy]
  exact ⟨w,wx,wy,tform,jform,by
    by_cases xz : x = z
    · exact Or.inl xz
    have guard := D.history.resolve_left xz
    right;refine ⟨?_,guard⟩
    rw [tform] at zt
    simp only [mem_insert,mem_singleton] at zt
    rcases zt with zx|zy|zw
    · exact (xz zx.symm).elim
    · exact (yz zy.symm).elim
    exact zw.symm⟩

theorem no_h_path (F : FiveLow v C rank O p t m h u g) (ha : a ∈ O p)
    (src : OuterSource v O t A s) (sm : σ s = m)
    (path : Walk (Away v O t A) s k) (bid : value v k (A k) < value v k {a,y}) : False := by
  have ac := (F.toTwoLow.paid.active p (by simp)).2 ha
  have strong := bid.trans_le (major_pair F.trial.nn (F.off D.yu) (F.highest.best k a ac))
  obtain ⟨B,step⟩ := give D.state.clear path (away_forward src.1 path) strong
  obtain ⟨τ,ready⟩ := D.state.shift_right F.toTwoLow.paid sm step
  have guard := (D.hhome.source D.state.home src
    (D.state.right F.toTwoLow.paid sm)).up step.better.rise
  have first := D.physical.release D.fresh
  rw [show insert y ({h,x} : Finset G) = insert x {h,y} by
    ext w;simp only [mem_insert,mem_singleton];tauto] at first
  have fresh : x ∉ ({h,y} : Finset G) := by simp [(F.off D.xu).symm,D.yx.symm]
  exact F.toTwoLow.no_p_pad ready (first.release fresh) (D.heads F).1 (F.h_guard D.yu)
    (D.heads F).2 (Heads.raise (F.h_head D.yu) F.high)
    (F.toTwoLow.p_pad ready.rise (F.off D.xu) guard)

end Departure

#print axioms Departure.trigger
#print axioms Departure.low_form
#print axioms Departure.no_h_path

end
end EFXNPlusFive.CommonTopMenu
