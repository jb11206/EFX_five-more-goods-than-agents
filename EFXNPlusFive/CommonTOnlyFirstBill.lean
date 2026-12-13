import EFXNPlusFive.CommonTOnlyTrial

/-! The private old p label cannot be covered by the whole original
triple at m; counteroffer that triple while physically retaining the
restricted t path. This is the first price test of [1258] §3. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G}
  {p t m i j r : I} {rank : I → ℕ} {h u g z a b : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem fund_core_pair {l : I} {x y : G} {w : ℝ}
    (cx : x ∈ C) (cy : y ∈ C) (pay : v l h ≤ w) :
    Heads v l {x,y} w :=
  pair_heads s.trial.nn ((s.highest.best l x cx).trans pay) ((s.highest.best l y cy).trans pay)

theorem exterior_triple_below_sponsor
    (hm : Home v O t m) (off : ¬ Home v O t i)
    (rr : r ∉ ({p,t,m} : Finset I)) (zc : z ∉ C) (zr : O r = {z})
    (ri : Home v O r i) (first : Arc v O p r)
    (quiet : ∀ l, l ≠ p → v l z ≤ value v l (O l))
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (jz : TOnly v O p t m j)
    (iBid : value v i (O i) < value v i {a,u}) (jBid : value v j (O j) < value v j {a,g}) :
    value v m (O t) < max (v m h) (v m z) := by
  apply lt_of_not_ge
  intro covers
  have cheapH := (le_max_left (v m h) (v m z)).trans covers
  have cheapZ := (le_max_right (v m h) (v m z)).trans covers
  have ac := (s.paid.active p (by simp)).2 ha
  have bc := (s.paid.active p (by simp)).2 hb
  have uc := (s.paid.active m (by simp)).2 s.at_u
  have jp : value v j (O j) ≤ value v j {h,g} :=
    jBid.le.trans (major_pair s.trial.nn s.hg (s.highest.best j a ac))
  have pp : value v p (O p) ≤ value v p ({z,b} : Finset G) := by
    have claim : value v p (O p) < v p z := by simpa only [Arc,zr,value,sum_singleton] using first
    exact claim.le.trans (atom_le s.trial.nn p (mem_insert_self ..))
  have pz : v p z ≤ value v p ({z,b} : Finset G) := atom_le s.trial.nn p (mem_insert_self ..)
  have high (l : I) := s.paid.paid l h s.highest.label
  have cloud (l : I) {w : ℝ} (hz : v l z ≤ w) (hh : v l h ≤ w)
      (ht : Heads v l (O t) w) : FourHeads v {a,u} {z,b} {h,g} (O t) l w :=
    ⟨pair_heads s.trial.nn hz ((s.highest.best l b bc).trans hh),
      s.fund_core_pair s.highest.label s.spare.mem hh, ht, s.fund_core_pair ac uc hh⟩
  apply s.exterior_private_trial (P := {z,b}) (M := O t) hm off rr zr ri jz iBid.le jp
  · intro x hx
    rcases mem_insert.mp hx with rfl|xc
    · simp
    rcases ((s.exterior_parts ha hb ab).cover x).mp xc with ix|it|im
    · exact .inr (.inr (.inr ix))
    rcases it with it
    · rcases mem_insert.mp it with rfl|it
      · simp
      exact .inr (.inr (.inl it))
    exact .inr (.inl im)
  · have sz : ({z,b} : Finset G).card ≤ 2 := (card_insert_le z {b}).trans (by simp)
    have st := card_pair s.hg
    have sk : ({a,u} : Finset G).card ≤ 2 := (card_insert_le a {u}).trans (by simp)
    rw [s.triple]
    omega
  · exact cloud p pz ((high p).trans pp) (fun x hx => (s.paid.efx p t x hx).trans pp)
  · exact cloud m cheapZ cheapH (self_heads s.trial.nn _ _)
  · exact fun l lp _ => cloud l (quiet l lp) (high l) (s.paid.efx l t)

end TwoLow
#print axioms TwoLow.exterior_triple_below_sponsor
end EFXNPlusFive.CommonTopMenu
