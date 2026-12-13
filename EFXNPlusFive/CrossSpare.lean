import EFXNPlusFive.CrossTwoNames
import EFXNPlusFive.SinglesEnd

/-!
# The spare arm and original inner seats

If b=d, q's original pair is contained in the new pool. All old
inner seats except p and the vacancy are therefore genuine singleton
seats, with their original H(U) bills. The opposite arm is necessarily
the vacancy: every occupied row already pays its pair.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C D J K Q S T U V Y : Finset G}
    {X : Finset I} {i j t h p α : I} {R A : I → Finset G} {k z g u x y b l m : G}
    [DecidableEq G] [DecidableEq I] [Fintype G]

variable [Fintype I] {P E Z : Finset I} {N B W : I → Finset G} {f : I → G}
  {s r e q w : I} {d : G}

namespace Docket
variable (a : Docket v C f W s P N U r E B Z e p q t d x y b l m α X w R z k)
include a

theorem spare_q (bd : b = d) : N q = {l,m} := by
  have he := a.right_pool
  rw [← erase_insert a.nd, he, ← bd, erase_insert a.bn]

theorem spare_out (bd : b = d) : q ∉ X := by
  have h : N q ⊆ B s := by rw [a.spare_q bd, a.new_pool]; simp
  exact fun hx => a.release_out a.hv a.floor (a.qs a.choice.toInventory) h le_rfl (a.chamber.sub hx)

theorem spare_rank (bd : b = d) : v p d < v p y := by
  have h := a.reject a.hv a.interior (a.before a.floor p (a.ps a.choice.toInventory))
    (show e ∉ Z.erase s from fun h => a.out (mem_of_mem_erase h))
  rw [a.new_pair, a.left_pair, pair_price _ _ a.xb, pair_price _ _ a.diff, bd] at h
  exact lt_of_add_lt_add_left h

theorem spare_buy (hg : g ∈ U) (hi : i ≠ s) :
    value v i {d,g} ≤ value v i (N i) := by
  have ne : d ≠ g := fun h => a.fresh (h.symm ▸ hg)
  exact a.choice.pairs_for a.hv a.quiet a.floor _ hi _
    (insert_subset a.pd (singleton_subset_iff.mpr (a.sub hg))) (card_pair ne)

theorem spare_price (bd : b = d) (hu : u ∈ ({l,m} : Finset G)) (hi : i ≠ s) :
    value v i {d,u} ≤ value v i (N i) := by
  have du : d ≠ u := fun h => a.bn ((bd.trans h).symm ▸ hu)
  by_cases hx : i ∈ X
  · obtain ⟨g, hg, high⟩ := a.fork.one_heavy a.confined hx
    have dg : d ≠ g := fun h => a.fresh (h.symm ▸ hg)
    apply le_trans _ (a.spare_buy hg hi)
    rw [pair_price _ _ du, pair_price _ _ dg]
    exact add_le_add_right (high u (by rw [a.new_pool]; exact mem_insert_of_mem hu)).le _
  apply a.right_floor _ (a.follow i hx) _ _ (card_pair du)
  rw [bd]
  exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hu))

theorem spare_arm (bd : b = d) : α = s := by
  by_contra hn
  have h := a.dear
  rw [offer_off _ hn, bd] at h
  exact h.not_ge (a.spare_price bd (mem_insert_self _ _) hn)

theorem spare_original (bd : b = d) :
    ∃ H : I → Finset G, Seats H ((X.erase s).erase p) (X.biUnion (headS v C U)) ∧
      ∀ i ∈ X, ∀ g ∈ H i, N i = {g} ∧ Covers v C U i {g} := by
  let L := (X.erase s).erase p
  let H := fun i => if i ∈ L then N i else ∅
  have unit (i : I) (hi : i ∈ L) : ∃ g, N i = {g} ∧ g ∈ headS v C U i := by
    obtain ⟨ip, hx⟩ := mem_erase.mp hi
    obtain ⟨his, ix⟩ := mem_erase.mp hx
    have n : i ∉ P := by
      rw [a.roots, mem_insert, mem_singleton]
      exact fun h => a.spare_out bd ((h.resolve_left ip) ▸ ix)
    obtain ⟨g, hnc, he⟩ := a.choice.bare _ his n
    exact ⟨g, he, mem_headS.mpr ⟨hnc, he ▸ a.before a.floor _ his⟩⟩
  have fact (i : I) (g : G) (hg : g ∈ H i) : N i = {g} ∧ g ∈ headS v C U i := by
    by_cases hi : i ∈ L
    · obtain ⟨j, he, hm⟩ := unit i hi
      have hgj : g = j := by simpa only [H, ite_eq_left hi, he, mem_singleton] using hg
      exact hgj.symm ▸ And.intro he hm
    simp [H,hi] at hg
  have m : MatchOn H L := by
    have ex (i : ↥L) : ∃ g, g ∈ H i.1 := by
      obtain ⟨g, he, _⟩ := unit _ i.2
      exact ⟨g, by simp [H, i.2, he]⟩
    choose f1 hf using ex
    refine ⟨f1, ?_, hf⟩
    intro i j hij
    apply Subtype.ext
    apply a.choice.unique i.1 j.1 (f1 i)
    · rw [(fact _ _ (hf i)).1]; simp
    rw [hij,(fact _ _ (hf j)).1]; simp
  refine ⟨H, m.seats ?_ a.chamber.active.card_eq, ?_⟩
  · intro g hg
    obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hg
    exact mem_biUnion.mpr ⟨i, mem_of_mem_erase (mem_of_mem_erase hi), (fact _ _ hm).2⟩
  intro i _ g hg
  exact ⟨(fact _ _ hg).1, (mem_headS.mp (fact _ _ hg).2).2⟩

theorem spare_singles (bd : b = d) : ∃ u h c,
    Singles v C (outerS v C U X) (X.biUnion (headS v C U)) X s p N U (B e) (B s)
      z x y d l m u h c := by
  obtain ⟨u, h, c, n⟩ := a.smallSupport
  have hu : u ∈ U := by rw [n.triple]; simp
  have hh : h ∈ U := by rw [n.triple]; simp
  have eu : U.erase u = {h,c} := by
    rw [n.triple, erase_insert (by simp [n.ab, n.ac])]
  have eh : U.erase h = {u,c} := by
    rw [n.triple, erase_insert_of_ne n.ab, erase_insert (by simp [n.bc])]
  have lp (i : I) (hi : i ∈ X)
      (hpi : Parallel (jGraph v C (outerS v C U X) (X.biUnion (headS v C U))) X p i) :
      Covers v C U i (U.erase u) := by
    obtain ⟨g, hg, paid⟩ := a.fork.attain _ hi
    exact n.left i hi hpi _ hg (a.fork.charge _ hi _ paid) ▸ paid
  have rp (i : I) (hi : i ∈ X)
      (hsi : Parallel (jGraph v C (outerS v C U X) (X.biUnion (headS v C U))) X s i) :
      Covers v C U i (U.erase h) := by
    obtain ⟨g, hg, paid⟩ := a.fork.attain _ hi
    exact n.right i hi hsi _ hg (a.fork.charge _ hi _ paid) ▸ paid
  have charge := a.dear
  rw [a.spare_arm bd, bd, offer_here] at charge
  have right := a.fork.right
  rw [a.spare_arm bd, bd] at right
  refine ⟨u, h, c, n.sides, a.new_pair.trans (by rw [bd]), a.new_pool, n.triple, a.left_pair,
    a.original, a.fork.left, right, charge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a.spare_rank bd,
    a.spare_original bd, fun _ hi => a.spare_buy hu hi,
    fun _ hi => a.spare_price bd (mem_insert_of_mem (mem_singleton_self _)) hi,
    q, a.spare_out bd, a.spare_q bd⟩
  · exact fun i hi hpi => eu ▸ lp i hi hpi
  · exact fun i hi hsi => eh ▸ rp i hi hsi
  · exact fun i hi hpi => a.fork.best_drop hu hh n.ab (lp i hi hpi)
  · exact fun i hi hsi => a.fork.best_drop hh hu n.ab.symm (rp i hi hsi)
  · exact fun _ hi _ hg =>
      a.fork.single_mixed hu n.sides.first n.leftPay n.left hi hg
  · exact fun _ hi _ hg =>
      a.fork.single_mixed hh n.sides.second n.rightPay n.right hi hg
  intro i hi
  rcases n.sides.all i hi with hpi | hsi
  · have sep : ¬ Parallel (jGraph v C (outerS v C U X) (X.biUnion (headS v C U))) X i s :=
      fun h' => n.sides.apart (a.fork.low.trans hi hpi h')
    exact a.fork.external_gain hi n.sides.second sep hh n.rightPay n.bc
      (a.fork.charge _ hi _ (show Covers v C U i {h,c} from eu ▸ lp i hi hpi))
  have sep : ¬ Parallel (jGraph v C (outerS v C U X) (X.biUnion (headS v C U))) X i p :=
    fun h' => n.sides.apart (a.fork.low.trans hi h'.symm hsi.symm)
  exact a.fork.external_gain hi n.sides.first sep hu n.leftPay n.ac
    (a.fork.charge _ hi _ (show Covers v C U i {u,c} from eh ▸ rp i hi hsi))

theorem spare_closed (bd : b = d) : False := by
  obtain ⟨u, h, c, single⟩ := a.spare_singles bd
  exact single.impossible a.fork.toCourt (a.venue a.menu) a.riseD a.retained a.floor

#print axioms spare_closed
#print axioms spare_original
#print axioms spare_arm
end Docket
end EFXNPlusFive.FreeHole
