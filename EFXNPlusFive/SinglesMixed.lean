import EFXNPlusFive.SinglesPier

/-! All mixed triple heads are paid by the shifted exterior.
The charge at a row of the same class is obtained by testing the dearer
other support, never by reserving an incompatible pair of rows. -/
namespace EFXNPlusFive.FreeHole.Singles
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]
    {v : I → G → ℝ} {C S T U D Y Q K J : Finset G} {X P : Finset I}
    {N R A : I → Finset G} {s p i j t : I} {z k x y d l m a b c f g : G}

namespace Table
variable (w : Table v C S T X s p N U D Y z x y d l m a b c P R k)
include w

theorem support_mem (hf : f = a ∨ f = b) : f ∈ U := by
  rcases hf with rfl | rfl <;> rw [w.sg.triple] <;> simp

theorem outsideY (hf : f = a ∨ f = b) : f ∉ Y :=
  disjoint_left.mp w.ct.sepY (w.support_mem hf)

theorem jshape (hf : f = a ∨ f = b) (hg : g ∈ Y) :
    (insert f (Y.erase g)).card = 3 ∧ insert f (Y.erase g) ⊆ C := by
  have hn : f ∉ Y.erase g := fun h => w.outsideY hf (mem_of_mem_erase h)
  exact ⟨by rw [card_insert_of_notMem hn,card_erase_of_mem hg,w.ct.pool.1],
    insert_subset (w.ct.retained.2 (w.support_mem hf)) ((erase_subset g _).trans w.ct.pool.2)⟩

theorem jheads {B : Finset G → Prop} (hf : f = a ∨ f = b) (hg : g ∈ Y)
    (pair : B (Y.erase g)) (mixed : ∀ u ∈ Y, B {f,u}) :
    ∀ e ∈ insert f (Y.erase g), B ((insert f (Y.erase g)).erase e) := by
  have hn : f ∉ Y.erase g := fun h => w.outsideY hf (mem_of_mem_erase h)
  apply head_insert hn pair
  intro e he
  have h1 : ((Y.erase g).erase e).card = 1 := by
    rw [card_erase_of_mem he,card_erase_of_mem hg,w.ct.pool.1]
  obtain ⟨u,hu⟩ := card_eq_one.mp h1
  rw [hu]
  exact mixed u (mem_of_mem_erase (mem_of_mem_erase
    (show u ∈ (Y.erase g).erase e by rw [hu]; exact mem_singleton_self _)))

theorem jinner (hf : f = a ∨ f = b) (hg : g ∈ Y) (hi : i ∈ X) :
    ∀ e ∈ insert f (Y.erase g), Below v C z i ((insert f (Y.erase g)).erase e) :=
  w.jheads (B := Below v C z i) hf hg (w.ct.pool_heads hi hg)
    (fun _ hu => w.inner_mix hf hi hu)

theorem jouter (hf : f = a ∨ f = b) (hg : g ∈ Y) (hi : i ∉ X) :
    Covers v C (insert f (Y.erase g)) i (R i) :=
  ⟨(w.ct.live _ hi).1.1,
    w.jheads (B := fun L => value v i L ≤ value v i (R i)) hf hg
      ((w.ct.live _ hi).1.2 _ hg) (fun _ hu => ((w.outer_mix hf hi hu).lt (w.ct.cheap _ hi)).le)⟩

theorem jtest (hf : f = a ∨ f = b) (hg : g ∈ Y) (hi : i ∈ X) (hj : j ∈ X)
    (sep : ¬Parallel (jGraph v C S T) X i j)
    (hp : Covers v C U j (U.erase f)) :
    Below v C z i (insert f (Y.erase g)) := by
  have hq := w.support_mem hf
  have hd : Disjoint (insert f (Y.erase g)) D := by
    simp [disjoint_left.mp w.ct.sep hq]
    exact w.ct.arms.symm.mono_left (erase_subset _ _)
  have he : Disjoint (insert f (Y.erase g)) (U.erase f) := by
    simp
    exact w.ct.sepY.symm.mono (erase_subset _ _) (erase_subset _ _)
  exact w.ct.triple_X ⟨by rw [card_erase_of_mem hq,w.ct.retained.1],
    (erase_subset f U).trans w.ct.retained.2⟩
    ⟨(w.jshape hf hg).1.ge.trans' (by decide),(w.jshape hf hg).2⟩
    (w.ct.sep.mono_left (erase_subset _ _)) hd he hi hj sep
    ((w.ct.charge _ hj _ hp).at w.ct.cost)
    (fun _ hi' => w.jinner hf hg hi') (fun _ hi' => (w.jouter hf hg hi').2)

theorem ja (hg : g ∈ Y) (hi : i ∈ X) (h : ¬ Parallel (jGraph v C S T) X p i) :
    Below v C z i (insert a (Y.erase g)) :=
  w.jtest (Or.inl rfl) hg hi w.sg.sides.first (fun e => h e.symm)
    (by simpa [w.sg.triple,w.facts] using w.left_high)

theorem jb (hg : g ∈ Y) (hi : i ∈ X) (h : ¬ Parallel (jGraph v C S T) X s i) :
    Below v C z i (insert b (Y.erase g)) :=
  w.jtest (Or.inr rfl) hg hi w.sg.sides.second (fun e => h e.symm)
    (by simpa [w.sg.triple,w.facts,erase_insert_of_ne] using w.right_high)

theorem jlow (hf : f = a ∨ f = b) (hg : g ∈ Y) (hi : i ∈ X) :
    Below v C z i (insert f (Y.erase g)) := by
  have ha : a ∉ Y.erase g := fun h => w.outsideY (Or.inl rfl) (mem_of_mem_erase h)
  have hb : b ∉ Y.erase g := fun h => w.outsideY (Or.inr rfl) (mem_of_mem_erase h)
  rcases w.sg.sides.all i hi with h | h
  · have eb := w.jb hg hi ((w.sg.sides.flip.right w.ct.low hi).mp h)
    rcases hf with rfl | rfl
    · apply eb.down
      simp only [value,sum_insert ha,sum_insert hb]
      exact add_le_add_left (w.sg.leftOrder _ hi h).le _
    exact eb
  have ea := w.ja hg hi ((w.sg.sides.right w.ct.low hi).mp h)
  rcases hf with rfl | rfl
  · exact ea
  apply ea.down
  simp only [value,sum_insert ha,sum_insert hb]
  exact add_le_add_left (w.sg.rightOrder _ hi h).le _

theorem vlow (hf : f = a ∨ f = b) (hi : i ∈ X) :
    ∀ e ∈ insert f Y, Below v C z i ((insert f Y).erase e) :=
  head_insert (B := Below v C z i) (w.outsideY hf) (w.ct.pool_whole hi)
    (fun _ hg => w.jlow hf hg hi)

end Table
#print axioms Table.jouter
#print axioms Table.vlow
end EFXNPlusFive.FreeHole.Singles
