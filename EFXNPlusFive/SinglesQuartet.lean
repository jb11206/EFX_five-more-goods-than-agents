import EFXNPlusFive.SinglesMixed

/-! A retained exterior pair cannot pay both Y and the exceptional mixed triple. -/
namespace EFXNPlusFive.FreeHole.Singles
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]
    {v : I → G → ℝ} {C S T U D Y Q K J : Finset G} {X P : Finset I}
    {N R A : I → Finset G} {s p i j t : I} {z k x y d l m a b c f g : G}

namespace Table
variable (w : Table v C S T X s p N U D Y z x y d l m a b c P R k)
include w

theorem my : m ∈ Y := by rw [w.sg.pool]; simp

theorem cheap_low (hf : f = a ∨ f = b) (hg : g ∈ Y) (hne : g ≠ m)
    (hi : i ∉ X) : Below v C k i (insert f (Y.erase g)) := by
  have size := w.jshape hf hg
  have inner := fun j hj => w.jinner hf hg (i := j) hj
  have h : g = y ∨ g = l := by
    simpa [w.sg.pool,hne] using hg
  rcases h with rfl | rfl
  · exact w.two.triple w.ct size
      (by rcases hf with rfl | rfl <;> simp [w.sg.pool,w.facts])
      (by rcases hf with rfl | rfl <;> simp [w.sg.pool,w.facts]) inner hi
  exact w.one.triple w.ct size
    (by rcases hf with rfl | rfl <;> simp [w.sg.pool,w.facts,erase_insert_of_ne])
    (by rcases hf with rfl | rfl <;> simp [w.sg.pool,w.facts,erase_insert_of_ne]) inner hi

theorem vouter (hf : f = a ∨ f = b) (keep : Keeps v X R A)
    (buy : Buys v X A Y) (pay : Buys v X A (insert f (Y.erase m)))
    (hi : i ∉ X) : Covers v C (insert f Y) i (A i) := by
  refine ⟨fun _ hg => ((w.ct.cheap _ hi).1 _ hg).trans (keep _ hi),?_⟩
  apply head_insert (B := fun L => value v i L ≤ value v i (A i)) (w.outsideY hf) (buy i hi)
  intro g hg
  by_cases h : g = m
  · rw [h]; exact pay _ hi
  exact ((w.cheap_low hf hg h hi).lt (w.ct.cheap _ hi)).le.trans (keep _ hi)

theorem release (hf : f = a ∨ f = b) (keep : Keeps v X R A)
    (buy : Buys v X A Y) (pay : Buys v X A (insert f (Y.erase m)))
    (cur : Freight X S K A) (hQ : Q.card = 2 ∧ Q ⊆ C) (hK : K.card = 2 ∧ K ⊆ C)
    (hQK : Disjoint Q K) (hQV : Disjoint Q (insert f Y)) (hKV : Disjoint K (insert f Y))
    (dock : Berth X T t Q (Covers v C U)) : False := by
  have hv : (insert f Y).card = 4 ∧ insert f Y ⊆ C :=
    ⟨by rw [card_insert_of_notMem (w.outsideY hf),w.ct.pool.1],
      insert_subset (w.ct.retained.2 (w.support_mem hf)) w.ct.pool.2⟩
  exact w.vn.release w.ct.split w.ct.count cur hQ hK hv hQK hQV hKV
    (dock.map (fun _ hi _ h => (w.cover_below h hi (w.vlow hf hi)).1))
    (fun _ hi => w.vouter hf keep buy pay hi)
    (w.witness (by rw [w.sg.pool]; exact (subset_insert _ _).trans (subset_insert _ _)))

theorem release_first (hf : f = a ∨ f = b) (keep : Keeps v X R A)
    (buy : Buys v X A Y) (pay : Buys v X A (insert f (Y.erase m)))
    (cur : Freight X S D A) : False := by
  rcases hf with h | h
  · subst f
    exact w.release (Or.inl rfl) keep buy pay cur
      (by simp [w.facts,insert_subset]) w.ct.packet (by simp [w.sg.newPair,w.facts])
      (by simp [w.sg.pool,w.facts]) (by simp [w.sg.pool,w.sg.newPair,w.facts])
      (w.left_berth w.left_high)
  subst f
  exact w.release (Or.inr rfl) keep buy pay cur
    (by simp [w.facts,insert_subset]) w.ct.packet (by simp [w.sg.newPair,w.facts])
    (by simp [w.sg.pool,w.facts]) (by simp [w.sg.pool,w.sg.newPair,w.facts])
    (w.right_berth w.right_high)

theorem release_last (keep : Keeps v X R A)
    (buy : Buys v X A Y) (pay : Buys v X A (insert b (Y.erase m)))
    (cur : Freight X S {d,a} A) : False :=
  w.release (Or.inr rfl) keep buy pay cur (by simp [w.facts,insert_subset])
    (by simp [w.facts,insert_subset]) (by simp [w.facts])
    (by simp [w.sg.pool,w.facts]) (by simp [w.sg.pool,w.facts])
    (w.left_berth w.xc)

end Table
#print axioms Table.release_first
#print axioms Table.release_last
end EFXNPlusFive.FreeHole.Singles
