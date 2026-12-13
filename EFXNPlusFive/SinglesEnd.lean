import EFXNPlusFive.SinglesPress

/-! The last menu keeps s vacant throughout. Its two difficult heads
are checked at p from d < y, and only at the actually occupied
other inner seats from their literal original prices. -/
namespace EFXNPlusFive.FreeHole.Singles
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]
    {v : I → G → ℝ} {C S T U D Y Q K J : Finset G} {X P : Finset I}
    {N R A : I → Finset G} {s p i j t : I} {z k x y d l m a b c f g : G}

namespace Table
variable (w : Table v C S T X s p N U D Y z x y d l m a b c P R k)
include w

theorem final_heads (hi : i ∈ X) (h : Covers v C U i K)
    (hda : value v i {d,a} ≤ value v i K)
    (hdm : value v i {d,m} ≤ value v i K) :
    Dual v C {d,a,m} (insert b (Y.erase m)) i K := by
  have ham := ((w.sg.mixA _ hi _ w.my).lt ((w.ct.charge _ hi _ h).at w.ct.cost)).le
  exact ⟨h.1,head3 (B := fun L => value v i L ≤ value v i K)
    (by simp [w.facts]) ham hdm hda,
    (w.cover_below h hi (w.jinner (Or.inr rfl) w.my hi)).1.2⟩

theorem fixed :
    Berth X T s {x,c} (Dual v C {d,a,m} (insert b (Y.erase m))) := by
  obtain ⟨H,seats,ok⟩ := w.sg.original
  refine berth_of_seats w.position.1 w.position.2 seats ?_ ?_
  · have hp := w.sg.sides.first
    have pay := (w.ct.charge _ hp _ w.xc).at w.ct.cost
    have amix := ((w.sg.mixA p hp y (by rw [w.sg.pool]; simp)).lt pay).le
    have ymix := ((w.ct.pool_pair hp (K := {y,m})
      (by simp [w.sg.pool,insert_subset]) (by simp [w.facts])).lt pay).le
    apply w.final_heads hp w.xc
    · apply le_trans _ amix
      rw [pair_comm d a,pair_price _ _ (by simp [w.facts]),pair_price _ _ (by simp [w.facts])]
      exact add_le_add_right w.sg.spare.le _
    apply le_trans _ ymix
    rw [pair_price _ _ (by simp [w.facts]),pair_price _ _ (by simp [w.facts])]
    exact add_le_add_left w.sg.spare.le _
  intro i hi g hg
  obtain ⟨his,hix⟩ := mem_erase.mp (mem_of_mem_erase hi)
  obtain ⟨eq,h⟩ := ok i hix g hg
  exact w.final_heads hix h (eq ▸ w.sg.first _ his) (eq ▸ w.sg.second _ his)

theorem final_outer (keep : Keeps v X R A) (buy : Buys v X A {d,a})
    (hi : i ∉ X) : Dual v C {d,a,m} (insert b (Y.erase m)) i (A i) := by
  have pay := keep.guards (fun _ hi' => w.jouter (Or.inr rfl) w.my hi') i hi
  have ham := ((w.outer_mix (Or.inl rfl) hi w.my).lt (w.ct.cheap _ hi)).le.trans (keep _ hi)
  have hdm := ((w.dm hi).lt (w.ct.cheap _ hi)).le.trans (keep _ hi)
  exact ⟨pay.1,head3 (B := fun L => value v i L ≤ value v i (A i))
    (by simp [w.facts]) ham hdm (buy i hi),pay.2⟩

theorem closed : False := by
  obtain ⟨B,base,cur,buy,rise⟩ := w.second
  let Z := insert b (Y.erase m)
  have old := base.guards (fun _ hi => w.jouter (Or.inr rfl) w.my hi)
  have offer (J : Finset G) (hJ : J ∈ ({Z} : Finset (Finset G))) :
      Offered v C S T X {d,a} B J := by
    rw [mem_singleton] at hJ
    rw [hJ]
    exact ⟨w.jshape (Or.inr rfl) w.my,
      by simp [Z,w.sg.pool,w.facts,erase_insert_of_ne],old,{x,c},s,
      by simp [w.facts,insert_subset],by simp [w.facts],
      by simp [Z,w.sg.pool,w.facts,erase_insert_of_ne],
      w.total_below (w.left_berth w.xc) (fun _ hi => w.jinner (Or.inr rfl) w.my hi)⟩
  obtain ⟨A,keep,⟨e,bought⟩ | ⟨J,hJ,e,bought⟩⟩ := w.vn.menu w.ct.nn w.ct.split cur
    (by simp [w.facts,insert_subset]) offer
  · exact w.release_last (base.trans keep) (keep.buys buy) (bought Z (mem_singleton_self _)) e
  rw [mem_singleton] at hJ
  subst J
  exact w.vn.swap w.ct.nn w.ct.generic w.ct.split w.ct.count cur e
    (w.keep.trans base) keep rise (by simp [w.facts,insert_subset])
    (by simp [w.facts,insert_subset]) (w.jshape (Or.inr rfl) w.my)
    (by simp [w.facts,insert_subset]) (by simp [Z,w.sg.pool,w.facts,erase_insert_of_ne])
    (by simp [w.facts]) (by simp [Z,w.sg.pool,w.facts,erase_insert_of_ne])
    w.fixed old (fun _ hi => w.final_outer (base.trans keep) bought hi)

end Table

theorem impossible (sg : Singles v C S T X s p N U D Y z x y d l m a b c)
    (ct : Court v C U S T X D Y R z k) (vn : Venue v C s P N X)
    (rise : Rise v s N D) (keep : Keeps v X N R)
    (paid : ∀ i, i ≠ s → ∀ g ∈ C, v i g ≤ value v i (N i)) :
    False :=
  Table.closed ⟨sg,ct,vn,rise,keep,paid⟩

#print axioms Table.fixed
#print axioms Singles.impossible
end EFXNPlusFive.FreeHole.Singles
