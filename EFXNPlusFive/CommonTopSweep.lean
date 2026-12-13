import EFXNPlusFive.CommonTopPalette

/-! Invariant and maximality on the finite two-anchor sweep.
The pair b+x with the current h-pad x is deliberately excepted,
and becomes paid only on an actual release of h+x. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {Q J : Finset G} {q y w c d l : G} {s : I}

structure Screen (v : I → G → ℝ) (O : I → Finset G) (t : I)
    (h b z x : G) (A : I → Finset G) : Prop where
  marked : x = z ∨ Whole v A {h,z}
  cross : ∀ l ∈ O t, l ≠ x → Whole v A {b,l}

namespace Screen
variable (D : Screen v O t h b z x A)
include D

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem up (rise : Rise v A B) : Screen v O t h b z x B :=
  ⟨D.marked.imp_right (fun w => w.up rise),fun l hl ne => (D.cross l hl ne).up rise⟩

theorem open_pad (E : Compass v C rank O p t m h u g z a b)
    (hx : x ∈ insert b (O t)) (guard : Whole v A {h,x}) (c : G) : Screen v O t h b z c A := by
  refine ⟨.inr (D.marked.elim (fun eq => eq ▸ guard) id),?_⟩
  intro l hl _
  by_cases e : l = x
  · rw [e];exact E.cheaper E.bc (E.pad_h hx) guard
  exact D.cross l hl e

theorem colours (E : Compass v C rank O p t m h u g z a b)
    (raise : Rise v O A) (hc : c ∈ insert b (O t)) (hd : d ∈ insert b (O t))
    (cx : c ≠ x) (dx : d ≠ x) (cd : c ≠ d) : Whole v A {c,d} := by
  rcases mem_insert.mp hc with cb|ct
  · rw [cb]
    exact D.cross d ((mem_insert.mp hd).resolve_left (fun e => cd (cb.trans e.symm))) dx
  rcases mem_insert.mp hd with db|dt
  · rw [db,pair_comm];exact D.cross c ct cx
  exact E.low_pair raise (by simp [ct]) (by simp [dt])

theorem unmarked (E : Compass v C rank O p t m h u g z a b)
    (raise : Rise v O A) (hc : c ∈ insert b (O t)) (cx : c ≠ x)
    (bad : ¬ Whole v A {a,c}) : c ∈ O t ∧ c ≠ z := by
  constructor
  · refine (mem_insert.mp hc).resolve_left ?_
    intro cb
    apply bad
    rw [cb,← E.pp]
    exact fun i => (E.psource i).trans (raise i)
  intro cz
  have xz : x ≠ z := fun e => cx (cz.trans e.symm)
  apply bad
  rw [cz]
  exact E.cheaper E.ac (E.toTwoLow.not_top E.zt) (D.marked.resolve_left xz)

end Screen

structure Sweep (v : I → G → ℝ) (O : I → Finset G)
    (p t m : I) (h u g z a b x y c d : G)
    (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m {a,y} {h,x} A σ
  palette : Palette (O t) b x y c d
  yt : y ∈ O t
  yz : y ≠ z
  yhome : HomeGuard v O t {a,y}
  hhome : HomeGuard v O t {h,x}
  screen : Screen v O t h b z x A
  seen : Seen v O {c,d,g,u}

namespace Sweep
variable (D : Sweep v O p t m h u g z a b x y c d A σ)
include D

omit [Fintype I] [Fintype G] in
theorem swap : Sweep v O p t m h u g z a b x y d c A σ :=
  ⟨D.state,D.palette.swap,D.yt,D.yz,D.yhome,D.hhome,D.screen,by rw [insert_comm];exact D.seen⟩

theorem round (E : Compass v C rank O p t m h u g z a b) :
    Round v C O p t m h u a g {a,y} {h,x} {c,d,g,u} A σ := by
  have R := D.palette
  refine ⟨D.state,E.palette_parts R,card_pair (E.pad_a R.ym),
    card_pair (E.pad_h R.xm),E.four_free R,by simp,by simp,by simp,by simp,
    E.want,E.toTwoLow.buyer,D.yhome,D.hhome,?_⟩
  by_cases high : v t h ≤ value v t {a,y}
  · exact .inl ⟨high,D.seen⟩
  have price : v t h ≤ value v t {c,d} := le_of_not_gt (fun lt =>
    (E.funded R D.hhome).not_gt (add_lt_add (lt_of_not_ge high) lt))
  refine Or.inr ⟨{c,d},?_,card_pair R.cd,price⟩
  intro l hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl <;> simp [E.pad_u R.cm,E.pad_u R.dm]

end Sweep

namespace FirstCross
variable (D : FirstCross v C O p t m h u g z a b x y w A σ)
include D

theorem sweep (E : Compass v C rank O p t m h u g z a b) :
    Sweep v O p t m h u g z a b x y b w A σ := by
  have L := E.toTwoLow
  have board : Palette (O t) b x y b w := by
    refine ⟨?_,D.yx.symm,(E.pt_ne E.bp D.xt).symm,D.wx.symm,
      (E.pt_ne E.bp D.yt).symm,D.wy.symm,D.bw L⟩
    rw [D.tt]
    ext l;simp only [mem_insert,mem_singleton];tauto
  refine ⟨D.state,board,D.yt,D.yz,D.yhome,D.hhome,
    ⟨D.history.imp_right And.right,?_⟩,D.seen.up E.trial.nn (subset_insert _ _)⟩
  intro l hl ne
  rw [D.tt] at hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with eq|eq|eq
  · exact (ne eq).elim
  · rw [eq];exact D.bypaid
  rw [eq];exact (D.cross_paid E.toFiveLow).2

end FirstCross

def Sweeping (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (h u g z a b : G) (A : I → Finset G) : Prop :=
  ∃ x y c d σ, Sweep v O p t m h u g z a b x y c d A σ

def Frontier (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (h u g z a b : G) (A : I → Finset G) : Prop :=
  ∀ B, Rise v A B → (∃ i, value v i (A i) < value v i (B i)) →
    Sweeping v O p t m h u g z a b B → False

omit [Fintype I] [Fintype G] in
theorem Frontier.up (maximal : Frontier v O p t m h u g z a b A)
    (rise : Rise v A B) : Frontier v O p t m h u g z a b B := by
  intro N up strict
  obtain ⟨i,hi⟩ := strict
  exact maximal _ (rise.trans up) ⟨i,(rise i).trans_lt hi⟩

theorem maximal_sweep (start : Sweeping v O p t m h u g z a b A) :
    ∃ B x y c d σ, Sweep v O p t m h u g z a b x y c d B σ ∧
      Frontier v O p t m h u g z a b B := by
  classical
  let V := univ.filter (Sweeping v O p t m h u g z a b)
  have ok : A ∈ V := mem_filter.mpr ⟨mem_univ _,start⟩
  obtain ⟨B,hB,top⟩ := exists_max_image V (fun B => ∑ i, value v i (B i)) ⟨A,ok⟩
  obtain ⟨x,y,c,d,σ,ready⟩ := (mem_filter.mp hB).2
  refine ⟨B,x,y,c,d,σ,ready,?_⟩
  intro N up strict frame
  obtain ⟨i,hi⟩ := strict
  exact (top N (mem_filter.mpr ⟨mem_univ _,frame⟩)).not_gt
    (sum_lt_sum (fun j _ => up j) ⟨i,mem_univ _,hi⟩)

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem sweep_max (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) :
    ∃ a b B x y c d σ, Compass v C rank O p t m h u g z a b ∧
      Sweep v O p t m h u g z a b x y c d B σ ∧ Frontier v O p t m h u g z a b B := by
  obtain ⟨a,b,x,y,w,A,τ,D⟩ := L.first_cross msrc hz bid mk
  have E := L.compass msrc hz bid mk D.pp D.arms D.wants
  obtain ⟨B,x',y',c,d,σ,new,fr⟩ := maximal_sweep
    (show Sweeping v O p t m h u g z a b A from ⟨_,_,_,_,_,D.sweep E⟩)
  exact ⟨a,b,B,x',y',c,d,σ,E,new,fr⟩

end TwoLow

#print axioms TwoLow.sweep_max
#print axioms Sweep.round

end
end EFXNPlusFive.CommonTopMenu
