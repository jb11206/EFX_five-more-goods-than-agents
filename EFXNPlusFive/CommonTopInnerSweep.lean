import EFXNPlusFive.CommonTopInnerRelay

/-! [1021] A single exterior anchor suffices. The displayed budget follows from an actual menu, not a whole-M payment. -/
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


namespace InnerStart
variable (F : InnerStart v C rank O p t m h u g z a b)
include F

theorem split_budget (money : v t h + v t h ≤ v t a + value v t (O t))
    (yt : y ∈ O t) : v t h + v t h ≤ value v t {a,y} + value v t ((O t).erase y) := by
  have price : value v t (O t) = v t y + value v t ((O t).erase y) := by
    simpa only [value,insert_erase yt] using (sum_insert (notMem_erase y (O t)) (f := v t))
  rwa [pair_price v t (F.pt_ne F.ap yt),add_assoc,← price]

theorem relay (money : v t h + v t h ≤ v t a + value v t (O t))
    (D : InnerFrame v O p t m h g a b y A σ)
    (hc : c ∈ Loose O t b g y) (sp : σ s = p)
    (K : Award v O p t m g g (Loose O t b g y) ((Loose O t b g y).erase c) A B σ s) :
    InnerRelay v C O p t m h a y c (O m) ((Loose O t b g y).erase c) A B σ s := by
  have S := F.loose_parts D.yt
  have fresh : c ∉ ({a,y} : Finset G) := fun e => S.pt c e hc
  have sub : Loose O t b g y ⊆ insert b (insert g (O t)) :=
    insert_subset_insert b (insert_subset_insert g (erase_subset ..))
  have pay := F.team D.state.rise D.arm D.bg (show y ∈ insert b (insert g (O t)) by
    simp [D.yt]) (sub hc)
  refine ⟨D.state,?_,F.pt_ne F.ap D.yt,
    (fun eq => fresh (by rw [← eq];simp)),notMem_erase _ _,F.mc_two,?_,K.guard,D.home,
    K.src,sp,K.step,pay,?_,?_⟩
  · rw [insert_erase hc];exact S
  · rw [card_erase_of_mem hc,F.loose_size D.yt]
  · have total := F.split_budget money D.yt
    have rest := mono_value F.trial.nn t
      (show (O t).erase y ⊆ Loose O t b g y from
        (subset_insert _ _).trans (subset_insert ..))
    have price : value v t (Loose O t b g y) =
        v t c + value v t ((Loose O t b g y).erase c) := by
      simpa only [value,insert_erase hc] using
        (sum_insert (notMem_erase c (Loose O t b g y)) (f := v t))
    have full : value v t (insert c {a,y}) = v t c + value v t {a,y} := by
      simp only [value,sum_insert fresh]
    apply le_of_not_gt
    intro short
    obtain ⟨one,two⟩ := max_lt_iff.mp short
    linarith only [one,two,full,price,total,rest]
  rw [insert_erase hc];exact D.other F

theorem improve (money : v t h + v t h ≤ v t a + value v t (O t))
    (D : InnerFrame v O p t m h g a b y A σ) :
    ∃ N c τ, InnerFrame v O p t m h g a b c N τ ∧ Rise v A N ∧
      ∃ i, value v i (A i) < value v i (N i) := by
  obtain ⟨c,hc,B,s,sp,K⟩ := D.offer F
  have step := F.relay money D hc sp K
  have ct : c ∈ O t := by
    rcases mem_insert.mp hc with eq|hx
    · apply False.elim
      apply step.unpaid F.toTwoLow
      rw [eq,← F.pp]
      exact fun i => (F.psource i).trans (D.state.rise i)
    have cg : c ≠ g := fun eq => (mem_erase.mp K.locked).1 eq.symm
    exact (mem_erase.mp ((mem_insert.mp hx).resolve_left cg)).2
  obtain ⟨home,N,τ,pose,rise,gain⟩ := step.next_y F.toTwoLow
  have seen := Seen.new D.state.rise K.request
  have smaller : (Loose O t b g y).erase c ⊆ Loose O t b g c := by
    intro x hx
    obtain ⟨ne,some⟩ := mem_erase.mp hx
    rcases mem_insert.mp some with xb|xg
    · simp [Loose,xb]
    rcases mem_insert.mp xg with eq|xt
    · simp [Loose,Ticket,eq]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ne,(mem_erase.mp xt).2⟩))
  refine ⟨N,c,τ,⟨pose,ct,home,(fun l hl => (D.arm l hl).up rise),D.bg.up rise,
    seen.up F.trial.nn smaller,?_⟩,rise,gain⟩
  by_contra bad
  push Not at bad
  exact (F.split_budget money ct).not_gt (add_lt_add bad.1 bad.2)

theorem impossible (D : PLaunch v O p t m h u g z a b A σ) : False := by
  classical
  let V := univ.filter (fun U => ∃ y τ, InnerFrame v O p t m h g a b y U τ)
  have here : A ∈ V := mem_filter.mpr ⟨mem_univ _,z,σ,F.start_frame D⟩
  obtain ⟨B,hB,top⟩ := exists_max_image V (fun U => ∑ i, value v i (U i)) ⟨A,here⟩
  obtain ⟨_,_,best⟩ := (mem_filter.mp hB).2
  obtain ⟨N,c,τ,next,up,i,gain⟩ := F.improve (F.budget D) best
  exact (top N (mem_filter.mpr ⟨mem_univ _,c,τ,next⟩)).not_gt
    (sum_lt_sum (fun j _ => up j) ⟨i,mem_univ _,gain⟩)

end InnerStart

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem mixed_demand : ∃ x ∈ O p, ∃ i, value v i (O i) < value v i {x,u} := by
  by_contra bad
  push Not at bad
  have mixed := fun i x hx => bad x hx i
  obtain ⟨z,zt,i,bid,_⟩ := L.preferred
  obtain ⟨a,b,A,σ,F,D⟩ := L.first_inside mixed zt bid (L.path_for_alt zt mixed bid)
  obtain ⟨_,_,initial⟩ := F.launch_p D
  exact F.impossible initial

end TwoLow

#print axioms InnerStart.impossible
#print axioms TwoLow.mixed_demand

end
end EFXNPlusFive.CommonTopMenu
