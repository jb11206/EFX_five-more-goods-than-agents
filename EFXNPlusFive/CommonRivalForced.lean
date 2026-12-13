import EFXNPlusFive.CommonRivalConfine
import EFXNPlusFive.CommonRivalFunds

/-! Recover the strict crossed triple in both genuine orientations,
and transport the reverse request along its actual disjoint suffix. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O A B : I → Finset G} {C : Finset G} {rank : I → ℕ}
  {h u g a b z x y w q L : G} {p t m i j k r : I} {σ τ : Equiv.Perm I}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem forced_J
    (offK : ∀ l, Walk (XArrow v O A p t) i l → value v l {b,y,g} ≤ value v l (A l)) :
    ∃ l, InX v O p t l ∧ Walk (XArrow v O A p t) i l ∧
      value v l (A l) < value v l {b,x,g} := by
  refine R0.force_cross_head R0.missing_quad (fun l lx f ff bid => R0.quad_confined lx ff bid) ?_ offK
  intro l _
  have eq : (O t).erase z = ({x,y} : Finset G) := by
    rw [R0.tt,erase_insert (by simp [R0.zx,R0.zy])]
  exact (show value v l (insert b ((O t).erase z)) ≤ value v l (A l) from
      (R0.nong R0.initial l).trans (R0.pose.rise l)) |> fun h' => by rwa [eq] at h'

theorem crossed_path
    (cut : SplitSource v C O A p t m i j r w L)
    (offK : ∀ l, Walk (XArrow v O B p t) j l → value v l {b,y,g} ≤ value v l (B l))
    (offR : ∀ l, Walk (XArrow v O A p t) i l → value v l {b,z,g} ≤ value v l (A l)) :
    ∃ l, InX v O p t l ∧ Walk (XArrow v O A p t) r l ∧
      ¬ Walk (XArrow v O A p t) i l ∧ value v l (A l) < value v l {b,z,g} := by
  obtain ⟨l,lx,old,bid⟩ := R0.swap.forced_J offK
  obtain ⟨path,prices⟩ := R0.forward old
  have claim := prices.trans_lt bid
  exact ⟨l,lx,cut.path.trans path,fun bad => (offR l bad).not_gt claim,claim⟩

theorem cone_fund_Hf
    (cut : SplitSource v C O A p t m i j r w L)
    (offK : ∀ l, Walk (XArrow v O B p t) j l → value v l {b,y,g} ≤ value v l (B l))
    (offR : ∀ l, Walk (XArrow v O A p t) i l → value v l {b,z,g} ≤ value v l (A l)) :
    ∀ n, Walk (XArrow v O A p t) i n → value v n {h,y} ≤ value v n (A n) := by
  intro n path
  apply le_of_not_gt
  intro nBid
  obtain ⟨l,lx,here,off,bid⟩ := R0.crossed_path cut offK offR
  have sub : ({b,z,g} : Finset G) ⊆ insert b (insert g (O t)) := by
    simp [insert_subset,R0.zt]
  have hc := R0.highest.label
  have yc := (R0.paid.active t (by simp)).2 R0.yt
  have xc := (R0.paid.active t (by simp)).2 R0.xt
  have zh : h ≠ z := R0.hz_ne R0.zt
  have xh : h ≠ x := R0.hz_ne R0.xt
  have yh : h ≠ y := R0.hz_ne R0.yt
  have bh : h ≠ b := R0.he
  have hg := R0.toTwoLow.hg
  have xd := R0.zx
  have xy := R0.xy
  have zy := R0.zy
  have gy := R0.distinct_tg R0.yt
  have by' := R0.distinct_pt R0.bp R0.yt
  apply R0.two_x_finish (pad:=x) path nBid.le cut.outside cut.bare cut.free here off bid.le
    cut.pay cut.cut yc xc (fun e he => R0.armset_core e (sub he)) _ _ _
    (R0.f_guard R0.initial sub R0.swap.j_size) (R0.m_triplet sub R0.swap.j_size)
  · intro f
    rw [R0.alt_eq]
    simp only [mem_insert,mem_singleton]
    tauto
  · have hw : h ≠ w := fun eq => R0.wc (eq ▸ hc)
    have yw : y ≠ w := fun eq => R0.wc (eq ▸ yc)
    intro f h'
    simp only [mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl
    · simp [hw,xh,bh,zh,hg]
    simp [yw,xy.symm,by'.symm,zy.symm,gy]
  have xb := (R0.distinct_pt R0.bp R0.xt).symm
  simp [xb,xd.symm,R0.distinct_tg R0.xt]

end Rivals
#print axioms Rivals.forced_J
#print axioms Rivals.cone_fund_Hf
end EFXNPlusFive.CommonTopMenu
