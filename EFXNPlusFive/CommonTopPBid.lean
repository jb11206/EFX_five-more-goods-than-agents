import EFXNPlusFive.CommonTopPFrame

/-! A maximal increasing p-sweep still has a paid, minimal physical
three-good objection. The one omitted pad is c and the old free
non-g triple has already been paid at the pre-shift prices. -/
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

abbrev Grab (g : G) (R : Finset G) (c : G) : Finset G := insert g (R.erase c)

def InMotion (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (h u g z a b : G) (A : I → Finset G) : Prop :=
  ∃ x y R σ, PFrame v O p t m h u g z a b x y R A σ

def Peak (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (h u g z a b : G) (A : I → Finset G) : Prop :=
  ∀ B, Rise v A B → (∃ i, value v i (A i) < value v i (B i)) →
    InMotion v O p t m h u g z a b B → False

theorem get_peak (start : InMotion v O p t m h u g z a b A) :
    ∃ B x y R σ, PFrame v O p t m h u g z a b x y R B σ ∧
      Rise v A B ∧ Peak v O p t m h u g z a b B := by
  classical
  let V := univ.filter (fun U => InMotion v O p t m h u g z a b U ∧ Rise v A U)
  have here : A ∈ V := mem_filter.mpr ⟨mem_univ _,start,fun _ => le_rfl⟩
  obtain ⟨B,hB,top⟩ := exists_max_image V (fun U => ∑ i, value v i (U i)) ⟨A,here⟩
  obtain ⟨⟨x,y,R,σ,D⟩,rise⟩ := (mem_filter.mp hB).2
  refine ⟨B,x,y,R,σ,D,rise,?_⟩
  intro W up strict frame
  obtain ⟨i,hi⟩ := strict
  exact (top W (mem_filter.mpr ⟨mem_univ _,frame,rise.trans up⟩)).not_gt
    (sum_lt_sum (fun j _ => up j) ⟨i,mem_univ _,hi⟩)

namespace PFrame
variable (D : PFrame v O p t m h u g z a b x y R A σ)
include D

theorem ng (F : PStart v C rank O p t m h u g z a b) : g ∉ R :=
  fun gr => (F.pads (D.fan.sub gr)).2.2.2 rfl

theorem grab_three (F : PStart v C rank O p t m h u g z a b) (hc : c ∈ R) :
    (Grab g R c).card = 3 := by
  unfold Grab
  rw [card_insert_of_notMem (show g ∉ R.erase c from
    fun e => D.ng F (mem_erase.mp e).2),card_erase_of_mem hc,D.fan.three]

theorem grab_fresh (F : PStart v C rank O p t m h u g z a b) (hc : c ∈ R) :
    c ∉ Grab g R c := by simp [Grab,(F.pads (D.fan.sub hc)).2.2.2]

omit [Fintype I] [Fintype G] [DecidableEq I] D in
theorem grab_pool (hc : c ∈ R) : insert c (Grab g R c) = insert g R := by
  rw [Grab,insert_comm,insert_erase hc]

theorem plain (F : Flip v C rank O p t m h u g z a b) : Whole v A R := by
  have S := D.round F
  have paid := F.toTwoLow.anchored D.state S.parts S.pcard S.hcard S.anchor S.highest
    S.locked F.want S.other S.four.le
  rwa [erase_insert (D.ng F.toPStart)] at paid

theorem offer (F : Flip v C rank O p t m h u g z a b) :
    ∃ c ∈ R, ∃ B s, Award v O p t m g g (insert g R) (Grab g R c) A B σ s := by
  have S := D.round F
  have L := F.toTwoLow
  have fail := L.four_demand D.state S.parts S.pcard S.hcard D.seen
    (atom_le F.trial.nn _ S.highest) (S.other.imp_right (by
      rintro ⟨_,sub,_,high⟩;exact high.trans (mono_value F.trial.nn _ sub)))
  unfold Early.Guarded at fail
  push Not at fail
  obtain ⟨i,c,hc,buy⟩ := fail
  have cg : c ≠ g := by
    intro eq
    rw [eq,erase_insert (D.ng F.toPStart)] at buy
    exact (D.plain F i).not_gt buy
  have cr := (mem_insert.mp hc).resolve_left cg
  rw [erase_insert_of_ne cg.symm] at buy
  have bad : ¬ Whole v A (Grab g R c) := fun all => (all i).not_gt buy
  have size := D.grab_three F.toPStart cr
  have sub : Grab g R c ⊆ insert g R := insert_subset_insert g (erase_subset ..)
  have guard : Early.Guarded v A (Grab g R c) := by
    intro j q hq
    have two : ((Grab g R c).erase q).card = 2 := by rw [card_erase_of_mem hq,size]
    obtain ⟨l,w,_,eq⟩ := card_eq_two.mp two
    have left := (erase_subset q (Grab g R c)).trans sub
    rw [eq] at left ⊢
    exact D.team_free F.toPStart (left (by simp)) (left (by simp)) j
  have two : 2 ≤ (Grab g R c).card := by rw [size];decide
  have home := D.state.current_home F.trial.toSelected
    (S.parts.into S.pcard.ge two S.hcard.ge sub)
    (L.simple_bill D.state S.parts S.pcard S.hcard guard)
  obtain ⟨s,k,B,src,_,_,act⟩ := launch D.state.clear (home.at_home D.state.home) bad
  refine ⟨c,cr,B,s,sub,.inr ⟨size,by simp [Grab]⟩,by simp [Grab],bad,guard,home,src,?_,act⟩
  by_contra no
  push Not at no
  exact L.no_bare_round D.state S.parts S.pcard S.hcard (atom_le F.trial.nn _ S.highest)
    S.other sub two size.le guard src no.1 no.2 act

end PFrame

#print axioms get_peak
#print axioms PFrame.offer

end
end EFXNPlusFive.CommonTopMenu
