import EFXNPlusFive.CommonTopFixedOffer

/-! After the fixed-BG ticket a+z+u has been installed the unused
triple is h+x+c. All previous candidate head tests are transported
at actual comparison prices. -/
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

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

/-- An honest pair in the loose pool pays all necessary incumbent
heads at the hole. Any pair demand with a bare source is impossible,
even if one incumbent is an expensive new triple. -/
theorem no_pair_bare (D : Pose v O p t m P H A σ) (S : Parts C P Q H)
    (pp : 2 ≤ P.card) (hh : 2 ≤ H.card)
    (pg : Early.Guarded v A P) (hg : Early.Guarded v A H)
    (loose : Y ⊆ Q) (yy : Y.card = 2) (pay : v t h ≤ value v t Y)
    (pprice : Heads v t P (value v t Y)) (hprice : Heads v t H (value v t Y))
    (sub : J ⊆ Q) (jc : J.card = 2)
    (src : OuterSource v O t A s) (np : σ s ≠ p) (nm : σ s ≠ m)
    (act : Slide v O t A B s J) : False := by
  obtain ⟨q,out,eq⟩ := D.aside_mem L.paid src.1 np nm
  have own := D.aside_whole src np nm
  rw [eq] at own
  have cap (i) := (L.paid.paid i h L.h_core).trans (D.rise i)
  rcases le_total (v t q) (value v t Y) with small|big
  · have ya := L.atom_pair (loose.trans S.core_middle) yy
    exact L.source_small D (S.into pp yy.ge hh loose) own out
      (fun i => ⟨pg i,Heads.raise (ya i) (cap i),hg i⟩)
      pay small ⟨pprice,covered L.trial.nn le_rfl,hprice⟩
  have ja := L.atom_pair (sub.trans S.core_middle) jc
  exact L.source_large D (S.into pp jc.ge hh sub) own out
    (fun i => ⟨pg i,Heads.raise (ja i) (cap i),hg i⟩) act eq (pay.trans big)
    ⟨Heads.raise pprice big,Heads.raise (ja t) (pay.trans big),Heads.raise hprice big⟩

end TwoLow

structure FixedShift (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (h u g z a b x c : G) (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m {b,g} {a,z,u} A σ
  physical : Parts C {b,g} (insert c {h,x}) {a,z,u}
  tt : O t = {x,z,c}
  bg_home : HomeGuard v O t {b,g}
  hx : Whole v A {h,x}
  hz : Whole v A {h,z}
  guard : Early.Guarded v A {a,z,u}
  jhome : HomeGuard v O t {a,z,u}
  high : v t a ≤ v t x

namespace FixedPair
variable (D : FixedPair v C O p t m h u g z a b x c A σ)
include D

theorem shift (E : Compass v C rank O p t m h u g z a b) (high : v t a ≤ v t x) :
    ∃ B τ, FixedShift v C O p t m h u g z a b x c B τ := by
  obtain ⟨B,s,W,sm,_⟩ := D.offer E
  obtain ⟨τ,next⟩ := D.state.shift_right E.toTwoLow.paid sm W.step
  have S : Parts C {b,g} (insert c {a,z,u}) {h,x} := by
    rw [show insert c ({a,z,u} : Finset G) = {a,z,c,u} by
      ext y;simp only [mem_insert,mem_singleton];tauto]
    exact D.physical
  have fresh : c ∉ ({a,z,u} : Finset G) :=
    by simp [(E.pt_ne E.ap D.ct).symm,(D.zc E).symm,E.tu D.ct]
  have rise := W.step.better.rise
  have old := D.hx_home.source D.state.home W.src (D.state.right E.toTwoLow.paid sm)
  exact ⟨B,τ,next,S.release fresh,D.tt,D.bg_home,old.up rise,D.hz.up rise,
    guard_up W.guard rise,W.home,high⟩

end FixedPair

namespace FixedShift
variable (D : FixedShift v C O p t m h u g z a b x c A σ)
include D

omit [Fintype I] [Fintype G] in
theorem xt : x ∈ O t := by rw [D.tt];simp

omit [Fintype I] [Fintype G] in
theorem ct : c ∈ O t := by rw [D.tt];simp

theorem hx_price (E : Compass v C rank O p t m h u g z a b) :
    value v t {h,z} ≤ value v t {h,x} := by
  rw [pair_price v t (E.toTwoLow.not_top E.zt),pair_price v t (E.toTwoLow.not_top D.xt)]
  exact add_le_add le_rfl (E.a_big.le.trans D.high)

theorem guard_bg (E : Compass v C rank O p t m h u g z a b) : Early.Guarded v A {b,g} :=
  guard_up (E.toTwoLow.pair_guarded E.bc E.toTwoLow.spare.mem) D.state.rise

theorem must (E : Compass v C rank O p t m h u g z a b) :
    ¬ Whole v A {h,c} := by
  intro good
  have L := E.toTwoLow
  have cap := E.low_pair D.state.rise (by simp [D.xt] : x ∈ insert u (insert g (O t)))
    (by simp [D.ct] : c ∈ insert u (insert g (O t)))
  have paid := Whole.pad E.trial.nn (L.not_top D.xt) D.hx good cap
  have le := mono_value E.trial.nn t (subset_insert c ({h,x} : Finset G))
  have hq := (atom_le E.trial.nn t (show h ∈ ({h,x} : Finset G) by simp)).trans le
  exact E.trial.no (D.state.finish_menu E.trial.nn L.paid D.physical
    (Subset.refl _) (Subset.refl _) (fun i => ⟨D.guard_bg E i,paid i,D.guard i⟩)
    ⟨Heads.raise (L.at_high E.bc L.spare.mem t) hq,covered E.trial.nn le_rfl,
      Heads.raise E.hz_bill ((D.hx_price E).trans le)⟩)

theorem xne (E : Compass v C rank O p t m h u g z a b) : x ≠ c := by
  intro he
  have size := E.triple
  have cz : c ≠ z := fun e => D.physical.th c (by simp) (by simp [e])
  rw [D.tt,he,insert_eq_of_mem (show c ∈ ({z,c} : Finset G) by simp),card_pair cz.symm] at size
  contradiction

theorem left (E : Compass v C rank O p t m h u g z a b) :
    Parts C {b,g} (insert x {h,c}) {a,z,u} ∧ x ∉ ({h,c} : Finset G) := by
  rw [show insert x ({h,c} : Finset G) = insert c {h,x} by
    ext y;simp only [mem_insert,mem_singleton];tauto]
  exact ⟨D.physical,by simp [(E.toTwoLow.not_top D.xt).symm,D.xne E]⟩

theorem no_bg (E : Compass v C rank O p t m h u g z a b)
    (src : OuterSource v O t A s) (sp : σ s = p)
    (act : Slide v O t A B s {h,c}) : False := by
  have L := E.toTwoLow
  have old := D.bg_home.source D.state.home src (D.state.left sp)
  have bx := E.cheaper E.bc (L.not_top D.xt) D.hx
  have gx := E.low_pair D.state.rise (by simp : g ∈ insert u (insert g (O t)))
    (by simp [D.xt] : x ∈ insert u (insert g (O t)))
  have bills := Whole.pad E.trial.nn E.bg old bx gx
  have cap : value v t (O p) ≤ value v t (insert x {b,g}) := by
    apply le_trans _ (mono_value E.trial.nn t
      (show ({b,x} : Finset G) ⊆ insert x {b,g} from
        insert_subset (by simp) (singleton_subset_iff.mpr (by simp))))
    rw [E.pp,pair_price v t E.ab,pair_price v t (E.pt_ne E.bp D.xt),add_comm (v t a)]
    exact add_le_add le_rfl D.high
  obtain ⟨τ,new⟩ := D.state.shift_left sp act
  obtain ⟨S,fresh⟩ := D.left E
  have hc := L.pair_guarded L.h_core (E.tc D.ct)
  exact E.trial.no (new.finish_menu E.trial.nn L.paid (S.back fresh)
    (Subset.refl _) (Subset.refl _)
    (fun i => ⟨guard_up hc new.rise i,guard_up bills act.better.rise i,guard_up D.guard act.better.rise i⟩)
    ⟨Heads.raise (L.at_high L.h_core (E.tc D.ct) t) (E.high.trans cap),
      covered E.trial.nn le_rfl,Heads.raise E.hz_bill (E.price.le.trans cap)⟩)

theorem new_pair (E : Compass v C rank O p t m h u g z a b) :
    ∃ B τ, FixedPair v C O p t m h u g z a b c x B τ ∧ Whole v B {h,x} := by
  have L := E.toTwoLow
  have actSub : ({h,c} : Finset G) ⊆ insert c {h,x} :=
    insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
  have two : 2 ≤ ({a,z,u} : Finset G).card :=
    (card_pair (E.pt_ne E.ap E.zt)).ge.trans
      (card_le_card (show ({a,z} : Finset G) ⊆ {a,z,u} by simp))
  have hc := card_pair (L.not_top D.ct)
  have home := D.state.current_home E.trial.toSelected
    (D.physical.into (card_pair E.bg).ge hc.ge two actSub)
    (fun i => ⟨D.guard_bg E i,guard_up (L.pair_guarded L.h_core (E.tc D.ct))
      D.state.rise i,D.guard i⟩)
  obtain ⟨s,k,B,src,_,_,act⟩ := launch D.state.clear (home.at_home D.state.home) (D.must E)
  by_cases sp : σ s = p
  · exact (D.no_bg E src sp act).elim
  by_cases sm : σ s = m
  · obtain ⟨τ,next⟩ := D.state.shift_right L.paid sm act
    obtain ⟨S,fresh⟩ := D.left E
    have parts : Parts C {b,g} {a,z,x,u} {h,c} := by
      rw [show ({a,z,x,u} : Finset G) = insert x {a,z,u} by
        ext y;simp only [mem_insert,mem_singleton];tauto]
      exact S.release fresh
    have shape : O t = {c,z,x} := by rw [D.tt];ext y;simp only [mem_insert,mem_singleton];tauto
    have hx := D.hx.up act.better.rise
    exact ⟨B,τ,⟨next,parts,shape,D.bg_home,home,D.hz.up act.better.rise,
      E.cheaper E.ac (L.not_top D.xt) hx,E.cheaper E.bc (L.not_top D.xt) hx⟩,hx⟩
  have top := atom_le E.trial.nn t (show h ∈ ({h,x} : Finset G) by simp)
  exact (L.no_pair_bare D.state D.physical (card_pair E.bg).ge two (D.guard_bg E)
    D.guard (subset_insert c {h,x}) (card_pair (L.not_top D.xt)) top
    (Heads.raise (L.at_high E.bc L.spare.mem t) top)
    (Heads.raise E.hz_bill (D.hx_price E)) actSub hc src sp sm act).elim

end FixedShift

namespace FixedPair
variable (D : FixedPair v C O p t m h u g z a b x c A σ)
include D

theorem impossible (E : Compass v C rank O p t m h u g z a b) (high : v t a ≤ v t x) :
    False := by
  obtain ⟨B,τ,next⟩ := D.shift E high
  obtain ⟨N,ρ,rest,covered⟩ := next.new_pair E
  obtain ⟨_,_,_,_,bad⟩ := rest.offer E
  exact bad covered

end FixedPair

#print axioms TwoLow.no_pair_bare
#print axioms FixedPair.impossible

end
end EFXNPlusFive.CommonTopMenu
