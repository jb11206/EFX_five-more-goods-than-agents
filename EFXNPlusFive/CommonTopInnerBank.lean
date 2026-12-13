import EFXNPlusFive.CommonTopInnerStart

/-! [1021] All mixed prices in the moving five-label set, without a whole-M guard. -/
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


abbrev Loose (O : I → Finset G) (t : I) (b g y : G) := insert b (Ticket O t g y)

structure InnerFrame (v : I → G → ℝ) (O : I → Finset G)
    (p t m : I) (h g a b y : G) (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m {a,y} (O m) A σ
  yt : y ∈ O t
  home : HomeGuard v O t {a,y}
  arm : ∀ l ∈ O t, Whole v A {b,l}
  bg : Whole v A {b,g}
  seen : Seen v O (Loose O t b g y)
  funds : v t h ≤ value v t {a,y} ∨ v t h ≤ value v t ((O t).erase y)

namespace InnerStart
variable (F : InnerStart v C rank O p t m h u g z a b)
include F

theorem bg : b ≠ g := fun e => F.toTwoLow.spare.free p (e ▸ F.bp)
theorem ag : a ≠ g := fun e => F.toTwoLow.spare.free p (e ▸ F.ap)
theorem ug : u ≠ g := fun e => F.toTwoLow.spare.free m (e ▸ F.toTwoLow.at_u)
theorem bu : b ≠ u := F.au F.bp

theorem not_b : b ∉ O t := fun h' => F.pt_ne F.bp h' rfl
theorem not_a : a ∉ O t := fun h' => F.pt_ne F.ap h' rfl

theorem old_t : value v t (O t) = v t z + value v t ((O t).erase z) := by
  simpa only [value,insert_erase F.zt] using
    (sum_insert (notMem_erase z (O t)) (f := v t))

theorem outside_hg (off : ¬ Home v O t i) :
    value v i {h,g} ≤ value v i (O i) := by
  rcases F.toTwoLow.origins i with pi|ti|mi
  · exact (F.toTwoLow.first_cut F.mixed).1 i pi
  · exact (off ti).elim
  exact F.toTwoLow.shut_m i mi

theorem bg_paid (D : Pose v O p t m P H A σ) (S : Parts C P Q H)
    (pp : P.card = 2) (hh : H.card = 2) (bq : b ∈ Q) (gq : g ∈ Q) :
    Whole v A {b,g} := by
  have L := F.toTwoLow
  have guard := L.pair_guarded (F.pc F.bp) L.spare.mem
  have sub : ({b,g} : Finset G) ⊆ Q := insert_subset bq (singleton_subset_iff.mpr gq)
  have home := D.current_home F.trial.toSelected
    (S.into pp.ge (card_pair F.bg).ge hh.ge sub)
    (L.simple_bill D S pp hh (guard_up guard D.rise))
  intro i
  by_cases hi : Home v O t i
  · exact home.at_home D.home i hi
  exact (major_pair F.trial.nn L.hg (F.highest.best i b (F.pc F.bp))).trans
    ((F.outside_hg hi).trans (D.rise i))

theorem flip_bound (small : v t b ≤ v t z) (cap : x ∈ C) (xb : x ≠ b) :
    value v t {x,b} ≤ value v t {h,z} := by
  rw [pair_price v t xb,pair_price v t (F.toTwoLow.not_top F.zt)]
  exact add_le_add (F.highest.best t x cap) small

theorem first_bank (D : PLaunch v O p t m h u g z a b A σ) :
    Whole v A (insert b ((O t).erase z)) := by
  have L := F.toTwoLow
  have S := F.remaining F.ab F.pp
  have four : (insert b (Ticket O t g z)).card ≤ 4 := by
    rw [card_insert_of_notMem (show b ∉ Ticket O t g z by
      simp [Ticket,F.bg,F.not_b]),F.dc_three]
  have sub : (O t).erase z ⊆ insert b (Ticket O t g z) :=
    (subset_insert _ _).trans (subset_insert ..)
  have two : ((O t).erase z).card = 2 := by rw [card_erase_of_mem F.zt,F.triple]
  have pay := L.anchored D.state S (card_pair (F.pt_ne F.ap F.zt)) F.mc_two
    (by simp) L.at_m (by simp [Ticket]) F.want (.inr ⟨_,sub,two,F.vhigh.le⟩) four
  rw [erase_insert_of_ne F.bg,erase_insert (show g ∉ (O t).erase z from
    fun e => L.spare.free t (mem_erase.mp e).2)] at pay
  exact pay

theorem all_b (D : PLaunch v O p t m h u g z a b A σ)
    (xt : x ∈ O t) : Whole v A {b,x} := by
  by_cases e : x = z
  · rw [e];exact D.pair
  exact (F.first_bank D).restrict F.trial.nn
    (insert_subset (by simp) (singleton_subset_iff.mpr (by simp [e,xt])))

theorem crossed_price (D : PLaunch v O p t m h u g z a b A σ) :
    v t b ≤ v t z ∧ v t z < v t a := by
  have mark := F.first_bank D t
  rw [D.state.home t (.refl : Home v O t t),F.old_t] at mark
  have bill : value v t (insert b ((O t).erase z)) = v t b + value v t ((O t).erase z) := by
    simp only [value,sum_insert (show b ∉ (O t).erase z by simp [F.not_b])]
  rw [bill] at mark
  have small := le_of_add_le_add_right mark
  refine ⟨small,?_⟩
  obtain ⟨y,hy,high⟩ := D.expensive
  have ua := (F.au F.ap).symm
  have ub := F.bu.symm
  rw [F.pp,mem_insert,mem_insert,mem_singleton] at hy
  rw [F.pp] at high
  have price := (le_max_left _ _).trans_lt high
  rcases hy with e|e|e
  · rw [e,erase_insert (show u ∉ ({a,b} : Finset G) by simp [ua,ub])] at price
    exact ((F.flip_bound small (F.pc F.ap) F.ab).not_gt price).elim
  · rw [e,erase_insert_of_ne ua,erase_insert (show a ∉ ({b} : Finset G) by simp [F.ab])] at price
    exact ((F.flip_bound small F.uc ub).not_gt price).elim
  rw [e,erase_insert_of_ne ub,erase_insert_of_ne F.ab,erase_singleton,
    insert_empty_eq,pair_comm u a] at high
  have key := (le_max_left _ _).trans_lt high
  rw [pair_price v t (F.toTwoLow.not_top F.zt),pair_price v t (F.au F.ap)] at key
  linarith only [key,F.highest.best t u F.uc]

theorem team (rise : Rise v O A) (arm : ∀ l ∈ O t, Whole v A {b,l})
    (bg : Whole v A {b,g}) (hx : x ∈ insert b (insert g (O t)))
    (hy : y ∈ insert b (insert g (O t))) : Whole v A {x,y} := by
  have L := F.toTwoLow
  have bside (l : G) (hl : l ∈ insert b (insert g (O t))) : Whole v A {b,l} := by
    rcases mem_insert.mp hl with e|hl
    · rw [e,insert_eq_of_mem (mem_singleton_self b)]
      exact fun i => by rw [value,sum_singleton];exact (L.paid.paid i b (F.pc F.bp)).trans (rise i)
    rcases mem_insert.mp hl with e|ht
    · exact e ▸ bg
    exact arm l ht
  rcases mem_insert.mp hx with e|hx'
  · rw [e];exact bside _ hy
  rcases mem_insert.mp hy with e|hy'
  · rw [e,pair_comm];exact bside _ hx
  rcases mem_insert.mp hx' with e|xt
  · rw [e]
    rcases mem_insert.mp hy' with ey|yt
    · rw [ey,insert_eq_of_mem (mem_singleton_self g)]
      exact fun i => by rw [value,sum_singleton];exact (L.paid.paid i g L.spare.mem).trans (rise i)
    rw [pair_comm];exact fun i => ((L.first_cut F.mixed).2.2 i y yt).trans (rise i)
  rcases mem_insert.mp hy' with e|yt
  · rw [e];exact fun i => ((L.first_cut F.mixed).2.2 i x xt).trans (rise i)
  exact (show Whole v O (O t) from F.tsource).restrict F.trial.nn
    (insert_subset xt (singleton_subset_iff.mpr yt)) |>.up rise

theorem loose_parts (yt : y ∈ O t) : Parts C {a,y} (Loose O t b g y) (O m) := by
  have S := ((F.toTwoLow.alternate_parts yt).back
    (fun e => (distinct F.paid).2.2 (F.paid.unique _ _ _ yt e))).reverse
  rw [F.pp,show (insert y {a,b} : Finset G) = insert b {a,y} by
    ext l;simp only [mem_insert,mem_singleton];tauto] at S
  exact S.back (by simp [F.ab.symm,F.pt_ne F.bp yt])

theorem loose_size (yt : y ∈ O t) : (Loose O t b g y).card = 4 := by
  rw [Loose,Ticket,card_insert_of_notMem (show b ∉ insert g ((O t).erase y) by
    simp [F.bg,F.not_b]),card_insert_of_notMem (show g ∉ (O t).erase y from
    fun e => F.toTwoLow.spare.free t (mem_erase.mp e).2),card_erase_of_mem yt,F.triple]

theorem start_frame (D : PLaunch v O p t m h u g z a b A σ) :
    InnerFrame v O p t m h g a b z A σ := by
  refine ⟨D.state,F.zt,D.home,(fun _ hx => F.all_b D hx),
    F.bg_paid D.state (F.loose_parts F.zt) (card_pair (F.pt_ne F.ap F.zt)) F.mc_two
      (by simp [Loose]) (by simp [Loose,Ticket]),?_,.inr F.vhigh.le⟩
  obtain ⟨i,buy⟩ := F.strict
  exact ⟨i,buy.le.trans (mono_value F.trial.nn _ (subset_insert ..))⟩

end InnerStart

#print axioms InnerStart.crossed_price
#print axioms InnerStart.start_frame

end
end EFXNPlusFive.CommonTopMenu
