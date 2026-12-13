import EFXNPlusFive.CommonTopSpokeExit

/-! The released h-anchor cannot survive. Some one of its two loose
pads is b or z, so if both h-pairs are paid no bypass is needed. -/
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


structure Ray (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (h u g z a b x y c d : G) (J : Finset G)
    (A : I → Finset G) (σ : Equiv.Perm I) : Prop
    extends Spoke v C O p t m {a,y} (Free u J (insert c {h,x})) J A σ where
  palette : Palette (O t) b x y c d
  yt : y ∈ O t
  yz : y ≠ z
  cargo : Cargo u g b d J
  released : Whole v A {h,x}
  screen : ∀ l, Screen v O t h b z l A
  seen : Seen v O J

namespace Ray
variable (D : Ray v C O p t m h u g z a b x y c d J A σ)
include D

theorem heavy (E : Compass v C rank O p t m h u g z a b) :
    ∃ K ⊆ (insert c {h,x} : Finset G), K.card = 2 ∧ value v t {h,z} ≤ value v t K := by
  have R := D.palette
  rcases E.heavy_side R D.yt D.yz with pay|pay
  · exact ⟨_,subset_insert _ _,card_pair (E.pad_h R.xm),E.hq R.xm pay⟩
  exact ⟨_,pair_into,card_pair (E.pad_h R.cm),E.hq R.cm pay⟩

theorem must (E : Compass v C rank O p t m h u g z a b) : ¬ Whole v A {h,c} := by
  intro paid
  have R := D.palette
  have other := (D.screen y).colours E D.state.rise R.xm R.cm R.xy R.yc.symm R.xc
  have guard := Whole.pad E.trial.nn (E.pad_h R.xm) D.released paid other
  obtain ⟨K,sub,_,price⟩ := D.heavy E
  exact E.h_exit R D.toSpoke D.cargo guard (price.trans (mono_value E.trial.nn _ sub))

theorem through_y (E : Compass v C rank O p t m h u g z a b)
    (src : OuterSource v O t A s) (sp : σ s = p) (act : Slide v O t A B s {h,c})
    (home : HomeGuard v O t {h,c}) : False := by
  have R := D.palette
  have up := act.better.rise
  have ay := D.phome.source D.state.home src (D.state.left sp)
  have ax := E.cheaper E.ac (E.pad_h R.xm) D.released
  have yx := (D.screen c).colours E D.state.rise R.ym R.xm R.yc R.xc R.xy.symm
  have heads := Whole.pad E.trial.nn (E.pad_a R.ym) ay ax yx
  have bill := (D.screen x).colours E D.state.rise R.cm R.dm R.xc.symm R.xd.symm R.cd t
  rw [D.state.home t (.refl : Home v O t t)] at bill
  obtain ⟨τ,next⟩ := D.state.shift_left sp act
  have physical := E.unload (E.palette_parts R.xturn).reverse R.xm R.dm R.xd D.cargo
  exact E.y_exit R ⟨next,physical,card_pair (E.pad_h R.cm),D.jj,guard_up D.jguard up,
    home,D.jhome⟩ D.cargo D.yt D.yz ((D.screen c).up up) (ay.up up) bill (guard_up heads up)

theorem impossible (E : Compass v C rank O p t m h u g z a b)
    (maximal : Frontier v O p t m h u g z a b A) : False := by
  have R := D.palette
  have sub : ({h,c} : Finset G) ⊆ Free u J (insert c {h,x}) :=
    pair_into.trans (Free.sub ..)
  have size := card_pair (E.pad_h R.cm)
  have home := D.ask E.toTwoLow sub size
  obtain ⟨s,k,B,src,_,_,act⟩ := launch D.state.clear (home.at_home D.state.home) (D.must E)
  by_cases sp : σ s = p
  · exact D.through_y E src sp act home
  by_cases sm : σ s = m
  · obtain ⟨τ,next⟩ := D.state.shift_right E.paid sm act
    exact maximal B act.better.rise act.improved ⟨c,y,x,d,τ,next,R.xturn,D.yt,D.yz,
      D.phome,home,(D.screen c).up act.better.rise,D.seen.up E.trial.nn (D.cargo.inside x)⟩
  obtain ⟨K,loose,kk,price⟩ := D.heavy E
  exact D.no_bare E.toTwoLow (loose.trans (Free.sub ..)) kk
    ((atom_le E.trial.nn t (by simp)).trans price)
    (Heads.raise (D.cargo.bill E R.dm) price) sub size src sp sm act

end Ray

namespace Sweep
variable (D : Sweep v O p t m h u g z a b x y c d A σ)
include D

theorem no_right (E : Compass v C rank O p t m h u g z a b)
    (maximal : Frontier v O p t m h u g z a b A)
    (W : Cargo u g b d J) (K : Award v O p t m u g {c,d,g,u} J A B σ s)
    (sm : σ s = m) : False := by
  have R := D.palette
  have up := K.step.better.rise
  obtain ⟨τ,next⟩ := D.state.shift_right E.paid sm K.step
  have hx := D.hhome.source D.state.home K.src (D.state.right E.paid sm)
  have screen (l : G) := (D.screen.open_pad E R.xm hx l).up up
  have physical := E.unload (E.palette_parts R) R.cm R.dm R.cd W
  have ray : Ray v C O p t m h u g z a b x y c d J B τ :=
    ⟨⟨next,physical,card_pair (E.pad_a R.ym),(W.size E R.dm).1,guard_up K.guard up,
      D.yhome,K.home⟩,R,D.yt,D.yz,W,hx.up up,screen,Seen.new D.state.rise K.request⟩
  exact ray.impossible E (maximal.up up)

end Sweep

#print axioms Ray.impossible
#print axioms Sweep.no_right

end
end EFXNPlusFive.CommonTopMenu
