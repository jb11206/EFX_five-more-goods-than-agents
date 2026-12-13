import EFXNPlusFive.CommonTopNoBare

/-! In a two-anchor crossing, every subset of the loose stock
omitting g is paid. Otherwise an inclusion-minimal objection frees
one of the two earlier strict home requests. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {Q J : Finset G} {q y : G} {s : I}

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem Patch.reverse (V : Patch C P T H) : Patch C H T P :=
  V.swap.flip.swap

omit [Fintype I] [Fintype G] in
theorem Parts.anchor (S : Parts C P Q H) (ha : a ∈ P)
    (gq : g ∈ Q) (sub : J ⊆ Q) (ng : g ∉ J) (size : 2 ≤ J.card) (hh : 2 ≤ H.card) :
    Patch C J {a,g} H := by
  have ag : a ≠ g := fun eq => S.pt a ha (eq ▸ gq)
  have left := S.swap.core_middle
  refine ⟨⟨size,sub.trans S.core_middle⟩,⟨(card_pair ag).ge,
      insert_subset (left ha) (singleton_subset_iff.mpr (S.core_middle gq))⟩,
    ⟨hh,S.core_right⟩,?_,fun y hy => S.th y (sub hy),?_⟩
  · intro x hx h'
    rcases mem_insert.mp h' with e|e
    · exact S.pt _ (e ▸ ha) (sub hx)
    exact ng ((mem_singleton.mp e) ▸ hx)
  intro x hx
  rcases mem_insert.mp hx with e|e
  · exact S.ph _ (e ▸ ha)
  exact S.th _ ((mem_singleton.mp e) ▸ gq)

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem Whole.restrict (nn : ∀ i g, 0 ≤ v i g) (all : Whole v A Q)
    (sub : J ⊆ Q) : Whole v A J :=
  fun i => (mono_value nn i sub).trans (all i)

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem minimal (rise : Rise v O A) (free : Q ⊆ C) (bad : ¬ Whole v A Q) :
    ∃ J ⊆ Q, 2 ≤ J.card ∧ Early.Guarded v A J ∧ ¬ Whole v A J := by
  unfold Whole at bad
  push Not at bad
  obtain ⟨J,sub,ne,⟨i,hi⟩,guard⟩ := Early.minimal_ticket L.trial.nn Q (B := A) bad
  refine ⟨J,sub,?_,guard,fun pay => (pay i).not_gt hi⟩
  by_contra small
  have pos := card_pos.mpr ne
  obtain ⟨x,eq⟩ := card_eq_one.mp (show J.card = 1 by omega)
  have xc := free (sub (show x ∈ J by rw [eq];simp))
  rw [eq,value,value,sum_singleton] at hi
  exact ((L.paid.paid i x xc).trans (rise i)).not_gt hi

theorem anchored (D : Pose v O p t m P H A σ)
    (S : Parts C P Q H) (pp : P.card = 2) (hh : H.card = 2)
    (ha : a ∈ P) (bearing : h ∈ H) (gq : g ∈ Q) (want : Wants v O t {a,g})
    (other : v t h ≤ value v t P ∨ ∃ R ⊆ Q, R.card = 2 ∧ v t h ≤ value v t R)
    (few : Q.card ≤ 4) : Whole v A (Q.erase g) := by
  by_contra bad
  obtain ⟨J,sub,two,guard,miss⟩ :=
    L.minimal D.rise ((erase_subset _ _).trans S.core_middle) bad
  have inside := sub.trans (erase_subset g Q)
  have small : J.card ≤ 3 := by
    have le := card_le_card sub
    rw [card_erase_of_mem gq] at le
    omega
  have ng : g ∉ J := fun hj => notMem_erase _ _ (sub hj)
  have patch := S.into pp.ge two hh.ge inside
  have home := D.current_home L.trial.toSelected patch (L.simple_bill D S pp hh guard)
  obtain ⟨s,k,B,src,_,_,act⟩ := launch D.clear (home.at_home D.home) miss
  have rise := D.rise.trans act.better.rise
  have high (i) := (L.paid.paid i h L.h_core).trans (rise i)
  have jpay := guard_up guard act.better.rise
  by_cases sp : σ s = p
  · obtain ⟨τ,new⟩ := D.shift_left sp act
    have frame := S.anchor ha gq inside ng two hh.ge
    have result := new.current_home L.trial.toSelected frame
      (fun i => ⟨jpay i,Heads.raise (L.atom_pair frame.middle.2
        (card_pair (fun he => S.pt a ha (he ▸ gq))) i) (high i),
        Heads.raise (L.atom_pair S.core_right hh i) (high i)⟩)
    obtain ⟨j,path,strict⟩ := want
    exact result.member j path strict
  by_cases sm : σ s = m
  · obtain ⟨τ,new⟩ := D.shift_right L.paid sm act
    have frame := (S.reverse.anchor bearing gq inside ng two pp.ge).reverse
    have result := new.current_home L.trial.toSelected frame
      (fun i => ⟨Heads.raise (L.atom_pair S.swap.core_middle pp i) (high i),
        Heads.raise (L.atom_pair frame.middle.2 (card_pair L.hg) i) (high i),jpay i⟩)
    obtain ⟨j,path,strict⟩ := L.buyer
    exact result.member j path strict
  exact L.no_bare_round D S pp hh (atom_le L.trial.nn t bearing)
    other inside two small guard src sp sm act

end TwoLow

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem pair_price (v : I → G → ℝ) (i : I) (ab : a ≠ b) :
    value v i {a,b} = v i a + v i b := by
  simp only [value,sum_insert (show a ∉ ({b} : Finset G) by simpa using ab),sum_singleton]

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem triple_price (v : I → G → ℝ) (i : I) (xyz : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) : value v i {x,y,z} = v i x + (v i y + v i z) := by
  simp only [value,sum_insert (show x ∉ ({y,z} : Finset G) by simp [xyz,xz]),
    sum_insert (show y ∉ ({z} : Finset G) by simpa using yz),sum_singleton]

namespace FirstCross
variable {w : G} (D : FirstCross v C O p t m h u g z a b x y w A σ)
include D

theorem ay (L : TwoLow v C rank O p t m h u g) : a ≠ y := by
  have ap : a ∈ O p := by rw [D.pp];simp
  exact fun e => (distinct L.paid).1 (L.paid.unique _ _ _ ap (e ▸ D.yt))

theorem bw (L : TwoLow v C rank O p t m h u g) : b ≠ w := by
  have bp : b ∈ O p := by rw [D.pp];simp
  have wt : w ∈ O t := by rw [D.tt];simp
  exact fun e => (distinct L.paid).1 (L.paid.unique _ _ _ bp (e ▸ wt))

theorem money (L : TwoLow v C rank O p t m h u g) :
    value v t {a,y} + value v t {b,w} = value v t (O p) + (v t y + v t w) := by
  rw [D.pp,pair_price v t D.arms,pair_price v t (D.ay L),pair_price v t (D.bw L)]
  exact add_add_add_comm _ _ _ _

theorem either_pair (F : FiveLow v C rank O p t m h u g) :
    v t h ≤ value v t {a,y} ∨ v t h ≤ value v t {b,w} := by
  have hi := D.hhome t (.refl : Home v O t t)
  rw [pair_comm,pair_price v t (F.toTwoLow.not_top D.xt).symm,
    D.tt,triple_price v t D.yx.symm D.wx.symm D.wy.symm] at hi
  have cap := add_le_add F.high (le_of_add_le_add_left hi)
  rw [← D.money F.toTwoLow] at cap
  by_contra h'
  push Not at h'
  exact cap.not_gt (add_lt_add h'.1 h'.2)

theorem cross_paid (F : FiveLow v C rank O p t m h u g) :
    Whole v A {b,w,u} ∧ Whole v A {b,w} := by
  have L := F.toTwoLow
  have free : g ∈ insert b ({w,g,u} : Finset G) := by simp
  have alt := (D.either_pair F).imp_right (fun hw =>
    (show ∃ R ⊆ insert b ({w,g,u} : Finset G), R.card = 2 ∧ v t h ≤ value v t R from
      ⟨{b,w},by simp,card_pair (D.bw L),hw⟩))
  have few : (insert b ({w,g,u} : Finset G)).card ≤ 4 := by
    have step := card_insert_le b ({w,g,u} : Finset G)
    have step' := card_insert_le w ({g,u} : Finset G)
    have step'' := card_insert_le g ({u} : Finset G)
    rw [card_singleton] at step''
    omega
  have all := L.anchored D.state D.physical (card_pair (D.ay L))
    (card_pair (L.not_top D.xt)) (by simp) (by simp) free D.wants alt few
  have bg : b ≠ g := fun e => L.spare.free p (show g ∈ O p by rw [D.pp,← e];simp)
  have wg : w ≠ g := fun e => L.spare.free t (show g ∈ O t by rw [D.tt,← e];simp)
  have ug : u ≠ g := fun e => L.spare.free m (e ▸ L.at_u)
  have sub : ({b,w,u} : Finset G) ⊆ (insert b ({w,g,u} : Finset G)).erase g := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> simp [bg,wg,ug]
  exact ⟨all.restrict L.trial.nn sub,all.restrict L.trial.nn
    ((show ({b,w} : Finset G) ⊆ {b,w,u} by simp).trans sub)⟩

/-- At an unrotated entrance both the second anchor and the free
cross pair exceed h at the omitted row. -/
theorem unrotated (F : FiveLow v C rank O p t m h u g)
    (xz : x = z) (high : value v t {h,z} < value v t (O p)) :
    v t h < value v t {a,y} ∧ v t h < value v t {b,w} := by
  have L := F.toTwoLow
  have cap : v t h + value v t (O t) < value v t {a,y} + value v t {b,w} := by
    rw [D.money L,D.tt,triple_price v t D.yx.symm D.wx.symm D.wy.symm,← add_assoc]
    rw [← xz,pair_price v t (L.not_top D.xt)] at high
    exact add_lt_add_left high _
  have bw := (D.cross_paid F).2 t
  rw [D.state.home t (.refl : Home v O t t)] at bw
  have ay := D.yhome t (.refl : Home v O t t)
  exact ⟨lt_of_not_ge (fun le => cap.not_ge (add_le_add le bw)),
    lt_of_not_ge (fun le => cap.not_ge (by rw [add_comm (value v t {a,y})];exact add_le_add le ay))⟩

end FirstCross

#print axioms TwoLow.anchored
#print axioms FirstCross.cross_paid
#print axioms FirstCross.unrotated

end
end EFXNPlusFive.CommonTopMenu
