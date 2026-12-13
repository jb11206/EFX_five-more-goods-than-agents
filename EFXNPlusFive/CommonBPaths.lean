import EFXNPlusFive.CommonBDuet
import EFXNPlusFive.CommonPriority
import EFXNPlusFive.CommonTopEconomy

/-! [1100] Positive private starts. The two strict suffixes are actually
disjoint: the second begins in the old t cone, while the first cannot
end there. Neither suffix may perturb a central seat. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


structure BStarts (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g a b : G) (i j r s : I) (x y : G) : Prop
    extends BPort v C rank O p t m h u g where
  ap : a ∈ O p
  bp : b ∈ O p
  ab : a ≠ b
  outer : BankSide v O p t i
  ask : value v i (O i) < value v i {b,u}
  inner : Home v O t j
  mj : ¬ Home v O m j
  want : value v j (O j) < value v j {a,g}
  jt : j ≠ t
  side : BankSide v O p t r
  sx : O r = {x}
  sy : O s = {y}
  rx : x ∉ C
  ry : y ∉ C
  xp : value v p (O p) < v p x
  yt : value v t (O t) < v t y
  payx : ∀ k, k ≠ p → v k x ≤ value v k (O k)
  payy : ∀ k, k ≠ t → v k y ≤ value v k (O k)
  ri : Home v O r i
  sj : Home v O s j
  ts : Home v O t s
  free_s : s ∉ ({p,t,m} : Finset I)

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem starts (inside : Home v O t m) (mix : HomeMixed v O p t u)
    (paid_g : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (tj : Home v O t j) (notp : ¬ Home v O p j) (notm : ¬ Home v O m j)
    (want : value v j (O j) < value v j {a,g}) (ip : i ≠ p)
    (ask : value v i (O i) < value v i {b,u}) :
    ∃ r s x y, BStarts v C rank O p t m h u g a b i j r s x y := by
  have gate : BPort v C rank O p t m h u g :=
    ⟨L,inside,mix,paid_g,fun _ hz _ bid _ tk => L.alt_low paid_g hz bid tk⟩
  have ti : ¬ Home v O t i := fun ti => (mix _ ti _ hb).not_gt ask
  have mi : ¬ Home v O m i := fun path => ti (inside.trans path)
  have jt : j ≠ t := by
    rintro rfl
    have high := L.paid.paid j h L.highest.label
    exact (L.arm_low paid_g .refl high ha).not_ge (high.trans want.le)
  obtain ⟨r,x,hr,rx,sx,px,ri,privx⟩ := L.trial.private_first ip.symm (by
    intro k hk path
    simp only [mem_insert,mem_singleton] at hk
    exact hk.resolve_right (fun h' => h'.elim (fun eq => ti (eq ▸ path)) (fun eq => mi (eq ▸ path))))
  obtain ⟨s,y,hs,ry,sy,ty,sj,privy⟩ := L.trial.private_first jt.symm (by
    intro k hk path
    simp only [mem_insert,mem_singleton] at hk
    exact (hk.resolve_left (fun eq => notp (eq ▸ path))).resolve_right
      (fun eq => notm (eq ▸ path)))
  refine ⟨r,s,x,y,gate,ha,hb,ab,⟨ti,ip⟩,ask,tj,notm,want,jt,
    ⟨fun tr => ti (tr.trans ri),fun e => hr (by simp [e])⟩,sx,sy,rx,ry,
    ?_,?_,?_,?_,ri,sj,.single ty,hs⟩
  · simpa [Arc,sx,value] using px
  · simpa [Arc,sy,value] using ty
  · exact fun k hp => by simpa [sx,value] using privx k hp
  exact fun k ht => by simpa [sy,value] using privy k ht

theorem outer_swing (inside : Home v O t m) (rp : r ≠ p)
    (ti : ¬ Home v O t i) (path : Home v O r i) (bid : value v i (O i) < value v i J) :
    ∃ σ, Swing v O p t m (swapIn O r J) σ := by
  obtain ⟨σ,rt⟩ := route (show Clear (Arrow v O) from L.trial.clear) path
  have fp : σ p = p := by
    by_contra moved
    exact rp (L.psource.no_entry (rt.along p moved).1)
  have ft : σ t = t := by
    by_contra moved
    exact ti (rt.along t moved).2
  have fm : σ m = m := by
    by_contra moved
    exact ti (inside.trans (rt.along m moved).2)
  refine ⟨σ,fp,ft,fm,?_⟩
  intro l _
  by_cases li : l = i
  · rw [li,rt.endslot,swapIn_self];exact bid.le
  have lr : σ l ≠ r := fun e => li (σ.injective (e.trans rt.endslot.symm))
  rw [swapIn_off _ lr]
  rcases rt.loose l li with e|edge
  · rw [e]
  exact le_of_lt edge

end TwoLow

namespace BStarts
variable (D : BStarts v C rank O p t m h u g a b i j r s x y)
include D

theorem sr : s ≠ r := fun e => D.side.1 (e ▸ D.ts)

theorem jp : j ≠ p :=
  fun e => (distinct D.paid).1.symm (D.psource.no_entry (e ▸ D.inner))

theorem it : i ≠ t := fun e => D.outer.1 (e.symm ▸ (.refl : Home v O t t))

theorem routes :
    ∃ σ : Equiv.Perm I, Swing v O p t m (swapIn (swapIn O r {b,u}) s {a,g}) σ ∧
      Swing v O p t m (swapIn (swapIn O r {b,u}) s {h,a}) σ := by
  obtain ⟨σ,ir,js,fm,moved⟩ := two_turns D.trial.clear D.ri D.sj
    (fun si => D.outer.1 (D.ts.trans si)) (fun mi => D.outer.1 (D.inside.trans mi)) D.mj
  have pin (l : I) (src : Source v O l) (hr : r ≠ l) (hs : s ≠ l) : σ l = l := by
    have ki : σ.symm l ≠ i := fun e => hr (ir.symm.trans ((congrArg σ e.symm).trans (σ.apply_symm_apply l)))
    have kj : σ.symm l ≠ j := fun e => hs (js.symm.trans ((congrArg σ e.symm).trans (σ.apply_symm_apply l)))
    rcases moved _ ki kj with fix|edge
    · exact (congrArg σ ((σ.apply_symm_apply l).symm.trans fix)).trans (σ.apply_symm_apply l)
    rw [σ.apply_symm_apply] at edge
    exact ((src _).not_gt edge).elim
  have fp := pin p D.psource D.side.2 (fun e => D.free_s (by simp [e]))
  have ft := pin t D.tsource (fun e => D.bare D.side (by simp [e]))
    (fun e => D.free_s (by simp [e]))
  have build (K : Finset G) (more : value v j (O j) < value v j K) :
      Swing v O p t m (swapIn (swapIn O r {b,u}) s K) σ := by
    refine ⟨fp,ft,fm,?_⟩
    intro k _
    by_cases ki : k = i
    · rw [ki,ir,swapIn_off K D.sr.symm,swapIn_self];exact D.ask.le
    by_cases kj : k = j
    · rw [kj,js,swapIn_self];exact more.le
    have kr : σ k ≠ r := fun e => ki (σ.injective (e.trans ir.symm))
    have ks : σ k ≠ s := fun e => kj (σ.injective (e.trans js.symm))
    rw [swapIn_off K ks,swapIn_off _ kr]
    rcases moved k ki kj with e|gain
    · rw [e]
    exact le_of_lt gain
  refine ⟨σ,build _ D.want,build _ ?_⟩
  have ha : h ≠ a := fun eq => (distinct D.paid).2.1
    (D.paid.unique p m h (eq.symm ▸ D.ap) D.toTwoLow.at_m)
  apply D.want.trans_le
  rw [pair_comm a g]
  exact major_pair D.trial.nn ha (D.highest.best j g D.toTwoLow.spare.mem)

end BStarts
#print axioms TwoLow.starts
#print axioms BStarts.routes
end
end EFXNPlusFive.CommonTopMenu

