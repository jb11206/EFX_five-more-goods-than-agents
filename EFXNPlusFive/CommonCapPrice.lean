import EFXNPlusFive.CommonCapExit
import Mathlib.Tactic.Linarith

/-! Both prices at p are for actual physical sets: the unconsumed
triple or a disjoint mixed obstruction. No statement about an arbitrary
subpair of a valuable triple is needed. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

namespace Large
variable (L : Large v C rank O p t m h u g R e)
include L

theorem opposite (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (hx : x ∈ R) (hy : y ∈ R) (xy : x ≠ y)
    (oi : Only v O p m i) (bid : value v i (O i) < value v i {a,x}) :
    value v p {b,y} ≤ value v p (O p) := by
  exact le_of_not_gt (fun want => (L.next ha hb ab hx hy xy oi bid want).1 .refl)

theorem he : h ≠ e := fun eq => L.am L.arm (eq ▸ L.toTwoLow.at_m)

theorem mixed_high (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b) (pp : O p = {a,b})
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (xz : x ≠ z) (yz : y ≠ z) (xy : x ≠ y) (rr : R = {x,y,z})
    (cheap : value v p {a,x} ≤ value v p (O p))
    (oi : Only v O p m i) (bid : value v i (O i) < value v i {a,x})
    (oj : Only v O p m j) (want : value v j (O j) < value v j {b,y}) :
    v p h ≤ value v p {b,y} := by
  have first := L.opposite ha hb ab hx hz xz oi bid
  have second := L.opposite hb ha ab.symm hy hz yz oj want
  have big := L.large
  rw [rr,pair_price _ _ L.he,triple_price _ _ xy xz yz] at big
  rw [pp,pair_price _ _ (L.ax ha hx),pair_price _ _ ab] at cheap
  rw [pp,pair_price _ _ (L.ax hb hz),pair_price _ _ ab] at first
  rw [pp,pair_price _ _ (L.ax ha hz),pair_price _ _ ab] at second
  rw [pair_price _ _ (L.ax hb hy)]
  have arm' := L.arm
  rw [pp,mem_insert,mem_singleton] at arm'
  rcases arm' with eq|eq <;> rw [eq] at big <;> linarith only [cheap,big,first,second]

theorem remains (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b) (pp : O p = {a,b})
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (xz : x ≠ z) (yz : y ≠ z) (xy : x ≠ y) (rr : R = {x,y,z})
    (cheap : value v p {a,x} ≤ value v p (O p)) :
    value v p (O p) ≤ value v p {b,y,z} := by
  have big := L.large
  rw [rr,pair_price _ _ L.he,triple_price _ _ xy xz yz] at big
  rw [pp,pair_price _ _ (L.ax ha hx),pair_price _ _ ab] at cheap
  rw [pp,pair_price _ _ ab,triple_price _ _ (L.ax hb hy) (L.ax hb hz) yz]
  have arm' := L.arm
  rw [pp,mem_insert,mem_singleton] at arm'
  rcases arm' with eq|eq
  · rw [eq] at big
    linarith only [big,L.highest.best p x (L.rc hx)]
  rw [eq] at big
  linarith only [big,cheap,L.highest.best p a (L.pc ha)]

theorem market_price (D : Book v O p t m R {a,x} σ)
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b) (pp : O p = {a,b})
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (xz : x ≠ z) (yz : y ≠ z) (xy : x ≠ y) (rr : R = {x,y,z})
    (cheap : value v p {a,x} ≤ value v p (O p)) :
    Whole v (seated O t {a,x} σ) {b,y} := by
  let i := σ.symm t
  have it : σ i = t := σ.apply_symm_apply t
  have oi := D.pre i (show Only v O p m (σ i) by rw [it];exact L.at_t)
  have bid := D.buyer it
  have cap := L.opposite ha hb ab hx hy xy oi bid
  have ok : Trade v O p R {b,y} := ⟨b,hb,y,hy,rfl,cap⟩
  intro j
  apply le_of_not_gt
  intro current
  have want := (D.gain j).trans_lt current
  have oj := L.next ha hb ab hx hy xy oi bid want
  have high := L.mixed_high ha hb ab pp hx hy hz xz yz xy rr cheap oi bid oj want
  exact L.bare_trade D (L.ends hb ha ab.symm hy hx xy.symm)
    (card_pair (L.ax hb hy)) high ok oj current

theorem blocked : False := by
  obtain ⟨P,σ,D⟩ := L.start
  obtain ⟨a,ha,x,hx,rfl,cheap⟩ := D.ok
  obtain ⟨b,ab,pp⟩ := split_pair L.pair ha
  have hb : b ∈ O p := by rw [pp];simp
  obtain ⟨y,z,yz,yzD⟩ := card_eq_two.mp (show (R.erase x).card = 2 by
    rw [card_erase_of_mem hx,L.count])
  have rr : R = {x,y,z} := by rw [← yzD,insert_erase hx]
  have hy : y ∈ R := by rw [rr];simp
  have hz : z ∈ R := by rw [rr];simp
  have xy : x ≠ y := fun eq => notMem_erase x R (by rw [yzD];simp [eq])
  have xz : x ≠ z := fun eq => notMem_erase x R (by rw [yzD];simp [eq])
  have ypaid := L.market_price D ha hb ab pp hx hy hz xz yz xy rr cheap
  have zpaid := L.market_price D ha hb ab pp hx hz hy xy yz.symm xz
    (by rw [rr,pair_comm y z]) cheap
  have guards : Early.Guarded v (seated O t {a,x} σ) {b,y,z} := by
    intro i
    apply pad_heads L.trial.nn (card_pair yz) ((L.old_pairs i y hy z hz).trans (D.gain i))
    intro d hd
    rw [pair_comm d b]
    rcases mem_insert.mp hd with rfl|eq
    · exact ypaid i
    rw [mem_singleton.mp eq];exact zpaid i
  have Y := L.ends hb ha ab.symm hy hx xy.symm
  have Z := L.ends hb ha ab.symm hz hx xz.symm
  have patch : Patch C {b,y,z} {a,x} (O m) := by
    refine ⟨⟨Y.left.1.trans (card_le_card (show ({b,y} : Finset G) ⊆ {b,y,z} by
      simp [subset_iff])),insert_subset (L.pc hb) (insert_subset (L.rc hy)
        (singleton_subset_iff.mpr (L.rc hz)))⟩,Y.middle,Y.right,?_,?_,Y.th⟩
    · intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact Y.pt _ (by simp)
      · exact Y.pt _ (by simp)
      exact Z.pt _ (by simp)
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact L.am hb
    · exact (L.outside hy).2
    exact (L.outside hz).2
  obtain ⟨q,qc,_,paid⟩ := L.private_bare D
  have up := L.remains ha hb ab pp hx hy hz xz yz xy rr cheap
  have cap := paid p
  rw [seated_off (show σ p ≠ t by rw [L.fix_p D];exact (distinct L.paid).1),L.fix_p D] at cap
  exact L.bare_end D patch ((L.paid.paid p h L.highest.label).trans up) guards qc paid (cap.trans up)

end Large
#print axioms Large.blocked
end
end EFXNPlusFive.CommonTopMenu
