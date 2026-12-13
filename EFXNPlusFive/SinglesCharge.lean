import EFXNPlusFive.SinglesQuartet

/-! If neither exceptional triple is bought, every head of the augmented
shifted pair is covered by each inner U-head price. The violating
head is tested directly, even if it is the old pair itself. -/
namespace EFXNPlusFive.FreeHole.Singles
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]
    {v : I → G → ℝ} {C S T U D Y Q K J : Finset G} {X P : Finset I}
    {N R A : I → Finset G} {s p i j t : I} {z k x y d l m a b c f g : G}

namespace Table
variable (w : Table v C S T X s p N U D Y z x y d l m a b c P R k)
include w

theorem gm : (insert m D).card = 3 ∧ insert m D ⊆ C := by
  simp [w.sg.newPair,w.facts,insert_subset]

theorem z_test (hf : f = a ∨ f = b)
    (hK : K.card = 2 ∧ K ⊆ C) (sub : K ⊆ insert m D) (hi : i ∈ X)
    (hb : Covers v C U i K) (hj : j ∈ X)
    (hp : Covers v C U j (U.erase f)) (sep : ¬ Parallel (jGraph v C S T) X i j) :
    Buys v X R (insert f (Y.erase m)) := by
  have hf' := w.support_mem hf
  have hmu : m ∉ U := disjoint_right.mp w.ct.sepY w.my
  have hju : Disjoint (insert m D) U := by simp [hmu,w.ct.sep.symm]
  have pier : Pier v C U S T X K (U.erase f) :=
    ⟨hK,⟨by rw [card_erase_of_mem hf',w.ct.retained.1],(erase_subset _ _).trans w.ct.retained.2⟩,
      hju.mono sub (erase_subset _ _),i,hi,j,hj,sep,hb,hp⟩
  have he : Disjoint (insert m D) (insert f (Y.erase m)) := by
    have hmf : m ≠ f := fun h => hmu (h.symm ▸ hf')
    simp [hmf.symm,disjoint_left.mp w.ct.sep hf']
    exact w.ct.arms.mono_right (erase_subset _ _)
  have he' : Disjoint (U.erase f) (insert f (Y.erase m)) := by
    simp
    exact w.ct.sepY.mono (erase_subset _ _) (erase_subset _ _)
  intro t ht
  exact ((pier.triple w.ct (w.jshape hf w.my) (he.mono_left sub) he'
    (fun _ hi' => w.jinner hf w.my hi') ht).lt (w.ct.cheap _ ht)).le

theorem g_inner (ha : ¬Buys v X R (insert a (Y.erase m)))
    (hb : ¬Buys v X R (insert b (Y.erase m))) (hi : i ∈ X) (h : Covers v C U i Q) :
    ∀ g ∈ insert m D, value v i ((insert m D).erase g) ≤ value v i Q := by
  intro g hg
  by_contra! threat
  have ht := Covers.grow h threat.le
  have h2 : ((insert m D).erase g).card = 2 := by rw [card_erase_of_mem hg,w.gm.1]
  have hc := (erase_subset g (insert m D)).trans w.gm.2
  rcases w.sg.sides.all _ hi with h' | h'
  · apply hb
    exact w.z_test (Or.inr rfl) ⟨h2,hc⟩ (erase_subset _ _) hi ht w.position.1
      (by simpa [w.sg.triple,w.facts,erase_insert_of_ne] using w.right_high)
      (fun hs => w.sg.sides.apart (w.ct.low.trans hi h' hs))
  apply ha
  exact w.z_test (Or.inl rfl) ⟨h2,hc⟩ (erase_subset _ _) hi ht w.sg.sides.first
    (by simpa [w.sg.triple,w.facts] using w.left_high)
    (fun hp => w.sg.sides.apart (w.ct.low.trans hi hp.symm h'.symm))

theorem g_outer (keep : Keeps v X R A) (buy : Buys v X A D)
    (hi : i ∉ X) : ∀ g ∈ insert m D, value v i ((insert m D).erase g) ≤ value v i (A i) := by
  have h1 := ((w.dm hi).lt (w.ct.cheap _ hi)).le.trans (keep _ hi)
  have h2 := ((w.xm hi).lt (w.ct.cheap _ hi)).le.trans (keep _ hi)
  have h3 := buy _ hi
  rw [w.sg.newPair] at h3 ⊢
  exact head3 (B := fun L => value v i L ≤ value v i (A i))
    (by simp [w.facts]) h3 (by rwa [pair_comm]) (by rwa [pair_comm])

theorem z_exit (ha : ¬Buys v X R (insert a (Y.erase m)))
    (hb : ¬Buys v X R (insert b (Y.erase m))) (keep : Keeps v X R A)
    (cur : Freight X S (insert a (Y.erase m)) A) (buy : Buys v X A D) : False := by
  have offer := fun i hi => w.jouter (Or.inl rfl) w.my (i := i) hi
  have berth := w.left_berth w.left_high
  have dock : Berth X T s {b,c} (Dual v C (insert m D) (insert a (Y.erase m))) := by
    apply berth.map
    intro i hi K hk
    exact ⟨hk.1,w.g_inner ha hb hi hk,(w.cover_below hk hi
      (w.jinner (Or.inl rfl) w.my hi)).1.2⟩
  exact w.vn.swap w.ct.nn w.ct.generic w.ct.split w.ct.count w.ct.initial cur w.keep keep w.rise
    ⟨w.ct.packet.1,subset_insert _ _⟩ (by simp [w.facts,insert_subset])
    (w.jshape (Or.inl rfl) w.my) w.gm (by simp [w.sg.pool,w.facts,erase_insert_of_ne])
    (by simp [w.sg.newPair,w.facts]) (by simp [w.sg.newPair,w.sg.pool,w.facts,erase_insert_of_ne])
    dock offer (fun _ hi => ⟨(keep.guards offer _ hi).1,w.g_outer keep buy hi,(keep.guards offer _ hi).2⟩)

end Table
#print axioms Table.g_inner
#print axioms Table.z_exit
end EFXNPlusFive.FreeHole.Singles
