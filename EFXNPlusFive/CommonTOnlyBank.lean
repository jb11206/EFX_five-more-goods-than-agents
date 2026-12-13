import EFXNPlusFive.CommonTOnlyHead

/-! Once the physical b–T pairs are paid, every original strict
bid for a proper triple from b+T belongs to the t-only region. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G}
  {p t m i j k : I} {rank : I → ℕ} {h u g a b x : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem low_triple_guard (xT : x ∈ O t)
    (bank : ∀ y ∈ O t, Whole v O {b,y}) :
    Early.Guarded v O (insert b ((O t).erase x)) := by
  have two : ((O t).erase x).card = 2 := by rw [card_erase_of_mem xT,s.triple]
  exact fun l => pad_heads s.trial.nn two (s.paid.efx l t x xT)
    (fun y yT => by rw [pair_comm]; exact bank y (mem_of_mem_erase yT) l)

theorem low_triple_outside (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (off : ¬ Home v O t i) (bid : value v i (O i) < value v i {a,u})
    (jz : TOnly v O p t m j) (gBid : value v j (O j) < value v j {a,g})
    (xT : x ∈ O t) (bank : ∀ y ∈ O t, Whole v O {b,y})
    (kz : ¬ TOnly v O p t m k) :
    value v k (insert b ((O t).erase x)) ≤ value v k (O k) := by
  have size : 2 ≤ (insert b ((O t).erase x)).card :=
    (show 2 ≤ ((O t).erase x).card by rw [card_erase_of_mem xT,s.triple]).trans
      (card_le_card (subset_insert ..))
  exact le_of_not_gt fun claim => kz (s.exterior_t_only ha hb ab off bid jz gBid
    (insert_subset_insert b (erase_subset ..)) size (s.low_triple_guard xT bank) claim)

end TwoLow
#print axioms TwoLow.low_triple_outside
end EFXNPlusFive.CommonTopMenu
