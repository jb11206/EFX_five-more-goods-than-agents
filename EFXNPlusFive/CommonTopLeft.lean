import EFXNPlusFive.CommonTopEarlier

/-! The a-anchor release. A paid post-move challenge either reaches
the fixed b+g exit or has a genuine strict pre-move buyer. If it
is still unpaid, the opposite release reduces to the h-anchor ray. -/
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


namespace Sweep
variable (D : Sweep v O p t m h u g z a b x y c d A σ)
include D

theorem left_request (E : Compass v C rank O p t m h u g z a b)
    (maximal : Frontier v O p t m h u g z a b A)
    (W : Cargo u g b d J) (K : Award v O p t m u g {c,d,g,u} J A B σ s)
    (sp : σ s = p)
    (F : Spoke v C O p t m {h,x} (Free u J (insert c {a,y})) J B τ)
    (home : HomeGuard v O t {a,c}) : ¬ Whole v B {a,c} := by
  intro paid
  have R := D.palette
  have up := K.step.better.rise
  have ay := D.yhome.source D.state.home K.src (D.state.left sp)
  have yc := D.screen.colours E D.state.rise R.ym R.cm R.xy.symm R.xc.symm R.yc
  rcases W with eq|⟨db,eq⟩
  · subst J
    have cheap := joint_menu_high (J := {d,g,u}) E.trial.nn
      (show c ∉ ({a,y} : Finset G) by simp [(E.pad_a R.cm).symm,R.yc.symm])
      R.cd (by simp) (E.funded R D.hhome)
    have fresh : c ∉ ({d,g,u} : Finset G) := by simp [E.pad_g R.cm,E.pad_u R.cm,R.cd]
    have size := (Cargo.size (Or.inl rfl) E R.dm).1
    have bad : ¬ Whole v A {a,c} := fun ac =>
      E.toTwoLow.pad_menu D.state (E.palette_parts R) fresh (card_pair (E.pad_h R.xm))
        sp K.step (Whole.pad E.trial.nn (E.pad_a R.ym) ay ac yc) K.guard cheap
    obtain ⟨ct,cz⟩ := D.screen.unmarked E D.state.rise R.cm R.xc.symm bad
    obtain ⟨N,act⟩ := D.state.bypass E.paid
      ((E.palette_parts R).into (card_pair (E.pad_a R.ym)).ge size
        (card_pair (E.pad_h R.xm)).ge K.inside) K.step bad paid
    obtain ⟨ρ,next⟩ := D.state.shift_left sp act
    have seen := Seen.new D.state.rise K.request
    exact maximal N act.better.rise act.improved ⟨x,c,y,d,ρ,next,R.yturn,ct,cz,home,
      D.hhome,D.screen.up act.better.rise,seen.up E.trial.nn (subset_insert _ _)⟩
  subst J
  exact E.pair_exit R db F D.yt D.yz (D.screen.up up) (ay.up up)
    (Whole.pad E.trial.nn (E.pad_a R.ym) (ay.up up) paid (yc.up up))

theorem no_left (E : Compass v C rank O p t m h u g z a b)
    (maximal : Frontier v O p t m h u g z a b A)
    (W : Cargo u g b d J) (K : Award v O p t m u g {c,d,g,u} J A B σ s)
    (sp : σ s = p) : False := by
  have R := D.palette
  have up := K.step.better.rise
  obtain ⟨τ,next⟩ := D.state.shift_left sp K.step
  have jj := (W.size E R.dm).1
  have F : Spoke v C O p t m {h,x} (Free u J (insert c {a,y})) J B
      (τ.trans (Equiv.swap p m)) :=
    ⟨E.toTwoLow.swap_pose E.msrc next,
      E.unload (E.palette_parts R).reverse R.cm R.dm R.cd W,card_pair (E.pad_h R.xm),
      jj,guard_up K.guard up,D.hhome,K.home⟩
  have sub : ({a,c} : Finset G) ⊆ Free u J (insert c {a,y}) :=
    pair_into.trans (Free.sub ..)
  have size := card_pair (E.pad_a R.cm)
  have home := F.ask E.toTwoLow sub size
  have bad := D.left_request E maximal W K sp F home
  have screen := D.screen.up up
  obtain ⟨ct,cz⟩ := screen.unmarked E F.state.rise R.cm R.xc.symm bad
  have seen := Seen.new D.state.rise K.request
  obtain ⟨i,k,N,src,_,_,act⟩ := launch F.state.clear (home.at_home F.state.home) bad
  have rise := act.better.rise
  by_cases ip : (τ.trans (Equiv.swap p m)) i = p
  · obtain ⟨ρ,moved⟩ := F.state.shift_left ip act
    have release := F.phome.source F.state.home src (F.state.left ip)
    have frame : Ray v C O p t m h u g z a b x c y d J N ρ :=
      ⟨⟨moved,E.unload (E.palette_parts R.yturn) R.ym R.dm R.yd W,
        size,jj,guard_up F.jguard rise,home,F.jhome⟩,R.yturn,ct,cz,W,release.up rise,
        fun l => (screen.open_pad E R.xm release l).up rise,seen⟩
    exact frame.impossible E (maximal.up (up.trans rise))
  by_cases im : (τ.trans (Equiv.swap p m)) i = m
  · obtain ⟨ρ,moved⟩ := F.state.shift_right E.paid im act
    exact (maximal.up up) N rise act.improved
      ⟨x,c,y,d,_,E.toTwoLow.swap_pose E.msrc moved,R.yturn,ct,cz,home,D.hhome,
        screen.up rise,seen.up E.trial.nn (W.inside y)⟩
  have pre : Earlier v C O p t m {a,y} J {h,x} A σ :=
    ⟨D.state,(E.palette_parts R).into (card_pair (E.pad_a R.ym)).ge jj
      (card_pair (E.pad_h R.xm)).ge K.inside,card_pair (E.pad_a R.ym),
      card_pair (E.pad_h R.xm),D.yhome,D.hhome,K.guard⟩
  obtain ⟨xz,tt⟩ := E.two_heavy R D.yt D.yz ct cz
  have cover := E.above
  rw [tt,erase_insert_of_ne D.yz,erase_insert_of_ne cz,erase_singleton,insert_empty_eq] at cover
  have loose : ({y,c} : Finset G) ⊆ Free u J (insert c {a,y}) :=
    (insert_subset (by simp) (singleton_subset_iff.mpr (by simp)) :
      ({y,c} : Finset G) ⊆ insert c {a,y}).trans (Free.sub ..)
  exact F.prior_no_bare E.toTwoLow pre (atom_le E.trial.nn t (by simp))
    (Heads.raise (W.bill E R.dm) (E.hq R.xm xz)) loose (card_pair R.yc) cover.le
    sub size src ip im act

theorem impossible (E : Compass v C rank O p t m h u g z a b)
    (maximal : Frontier v O p t m h u g z a b A) : False := by
  obtain ⟨_,_,_,_,_,F,W,K⟩ := D.choose E
  exact K.which.elim (F.no_left E maximal W K) (F.no_right E maximal W K)

end Sweep

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

/-- Full M-origin exclusion [971]. Only the original Trial
positivity on C is assumed. No tie-breaking is used. -/
theorem m_excluded (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z))) :
    ¬ Walk (Arrow v O) m k := by
  intro mk
  obtain ⟨_,_,_,_,_,_,_,_,E,D,top⟩ := L.sweep_max msrc hz bid mk
  exact D.impossible E top

end TwoLow

#print axioms Sweep.no_left
#print axioms Sweep.impossible
#print axioms TwoLow.m_excluded

end
end EFXNPlusFive.CommonTopMenu
