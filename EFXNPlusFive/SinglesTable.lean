import EFXNPlusFive.FreeVenue
import EFXNPlusFive.CrossSingles

/-!
# Two single-support classes: fixed physical data

Coordinates: U = a,b,c; the shifted pair D = x,d; and Y = y,l,m.
The first singleton reserve z and the target reserve k are independent.
-/
namespace EFXNPlusFive.FreeHole.Singles
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]
    {v : I → G → ℝ} {C S T U D Y Q K J : Finset G} {X P : Finset I}
    {N R A : I → Finset G} {s p i j t : I} {z k x y d l m a b c f g : G}

structure Table (v : I → G → ℝ) (C S T : Finset G) (X : Finset I) (s p : I)
    (N : I → Finset G) (U D Y : Finset G) (z x y d l m a b c : G)
    (P : Finset I) (R : I → Finset G) (k : G) : Prop where
  sg : Singles v C S T X s p N U D Y z x y d l m a b c
  ct : Court v C U S T X D Y R z k
  vn : Venue v C s P N X
  rise : Rise v s N D
  keep : Keeps v X N R
  paid : ∀ i, i ≠ s → ∀ g ∈ C, v i g ≤ value v i (N i)

omit [DecidableEq I] [Fintype I] [Fintype G] in
private theorem two_ne (h : ({a,b} : Finset G).card = 2) : a ≠ b := by
  intro e; simp [e] at h

omit [DecidableEq I] [Fintype I] [Fintype G] in
private theorem three_ne (h : ({a,b,c} : Finset G).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hbc : b ≠ c := by
    intro e; subst c
    have : ({a,b} : Finset G).card ≤ 2 := by
      by_cases h : a = b
      · simp [h]
      rw [card_pair h]
    simp at h; omega
  have hab : a ≠ b := by intro e; subst a; simp [hbc] at h
  have hac : a ≠ c := by intro e; subst a; simp [hbc] at h
  exact ⟨hab,hac,hbc⟩

namespace Table
variable (w : Table v C S T X s p N U D Y z x y d l m a b c P R k)
include w

theorem facts :
    a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ x ∈ C ∧ d ∈ C ∧ y ∈ C ∧ l ∈ C ∧ m ∈ C ∧
    a ≠ b ∧ b ≠ a ∧ a ≠ c ∧ c ≠ a ∧ a ≠ x ∧ x ≠ a ∧ a ≠ d ∧ d ≠ a ∧ a ≠ y ∧ y ≠ a ∧ a ≠ l ∧ l ≠ a ∧ a ≠ m ∧ m ≠ a ∧
    b ≠ c ∧ c ≠ b ∧ b ≠ x ∧ x ≠ b ∧ b ≠ d ∧ d ≠ b ∧ b ≠ y ∧ y ≠ b ∧ b ≠ l ∧ l ≠ b ∧ b ≠ m ∧ m ≠ b ∧
    c ≠ x ∧ x ≠ c ∧ c ≠ d ∧ d ≠ c ∧ c ≠ y ∧ y ≠ c ∧ c ≠ l ∧ l ≠ c ∧ c ≠ m ∧ m ≠ c ∧
    x ≠ d ∧ d ≠ x ∧ x ≠ y ∧ y ≠ x ∧ x ≠ l ∧ l ≠ x ∧ x ≠ m ∧ m ≠ x ∧
    d ≠ y ∧ y ≠ d ∧ d ≠ l ∧ l ≠ d ∧ d ≠ m ∧ m ≠ d ∧
    y ≠ l ∧ l ≠ y ∧ y ≠ m ∧ m ≠ y ∧
    l ≠ m ∧ m ≠ l := by
  obtain ⟨ab,ac,bc⟩ := three_ne (show ({a,b,c} : Finset G).card = 3 by
    rw [← w.sg.triple,w.ct.retained.1])
  obtain ⟨yl,ym,lm⟩ := three_ne (show ({y,l,m} : Finset G).card = 3 by
    rw [← w.sg.pool,w.ct.pool.1])
  have xd := two_ne (show ({x,d} : Finset G).card = 2 by rw [← w.sg.newPair,w.ct.packet.1])
  have ha : a ∈ U := by rw [w.sg.triple]; simp
  have hb : b ∈ U := by rw [w.sg.triple]; simp
  have hc : c ∈ U := by rw [w.sg.triple]; simp
  have hx : x ∈ D := by rw [w.sg.newPair]; simp
  have hd : d ∈ D := by rw [w.sg.newPair]; simp
  have hy : y ∈ Y := by rw [w.sg.pool]; simp
  have hl : l ∈ Y := by rw [w.sg.pool]; simp
  have hm : m ∈ Y := by rw [w.sg.pool]; simp
  have ax : a ≠ x := fun h => disjoint_left.mp w.ct.sep ha (h.symm ▸ hx)
  have ad : a ≠ d := fun h => disjoint_left.mp w.ct.sep ha (h.symm ▸ hd)
  have ay : a ≠ y := fun h => disjoint_left.mp w.ct.sepY ha (h.symm ▸ hy)
  have al : a ≠ l := fun h => disjoint_left.mp w.ct.sepY ha (h.symm ▸ hl)
  have am : a ≠ m := fun h => disjoint_left.mp w.ct.sepY ha (h.symm ▸ hm)
  have bx : b ≠ x := fun h => disjoint_left.mp w.ct.sep hb (h.symm ▸ hx)
  have bd : b ≠ d := fun h => disjoint_left.mp w.ct.sep hb (h.symm ▸ hd)
  have by' : b ≠ y := fun h => disjoint_left.mp w.ct.sepY hb (h.symm ▸ hy)
  have bl : b ≠ l := fun h => disjoint_left.mp w.ct.sepY hb (h.symm ▸ hl)
  have bm : b ≠ m := fun h => disjoint_left.mp w.ct.sepY hb (h.symm ▸ hm)
  have cx : c ≠ x := fun h => disjoint_left.mp w.ct.sep hc (h.symm ▸ hx)
  have cd : c ≠ d := fun h => disjoint_left.mp w.ct.sep hc (h.symm ▸ hd)
  have cy : c ≠ y := fun h => disjoint_left.mp w.ct.sepY hc (h.symm ▸ hy)
  have cl : c ≠ l := fun h => disjoint_left.mp w.ct.sepY hc (h.symm ▸ hl)
  have cm : c ≠ m := fun h => disjoint_left.mp w.ct.sepY hc (h.symm ▸ hm)
  have xy : x ≠ y := fun h => disjoint_left.mp w.ct.arms hx (h.symm ▸ hy)
  have xl : x ≠ l := fun h => disjoint_left.mp w.ct.arms hx (h.symm ▸ hl)
  have xm : x ≠ m := fun h => disjoint_left.mp w.ct.arms hx (h.symm ▸ hm)
  have dy : d ≠ y := fun h => disjoint_left.mp w.ct.arms hd (h.symm ▸ hy)
  have dl : d ≠ l := fun h => disjoint_left.mp w.ct.arms hd (h.symm ▸ hl)
  have dm : d ≠ m := fun h => disjoint_left.mp w.ct.arms hd (h.symm ▸ hm)
  exact ⟨w.ct.retained.2 ha,
    w.ct.retained.2 hb,
    w.ct.retained.2 hc,
    w.ct.packet.2 hx,
    w.ct.packet.2 hd,
    w.ct.pool.2 hy,
    w.ct.pool.2 hl,
    w.ct.pool.2 hm,
    ab,ab.symm,ac,ac.symm,ax,ax.symm,ad,ad.symm,ay,ay.symm,al,al.symm,am,am.symm,bc,
    bc.symm,bx,bx.symm,bd,bd.symm,by',by'.symm,bl,bl.symm,bm,bm.symm,cx,cx.symm,cd,
    cd.symm,cy,cy.symm,cl,cl.symm,cm,cm.symm,xd,xd.symm,xy,xy.symm,xl,xl.symm,xm,
    xm.symm,dy,dy.symm,dl,dl.symm,dm,dm.symm,yl,yl.symm,ym,ym.symm,lm,
    lm.symm⟩

theorem position : s ∈ X ∧ p ∈ X.erase s := by
  have hp := w.sg.sides.first
  have hs := w.sg.sides.second
  exact ⟨hs,mem_erase.mpr ⟨fun e => w.sg.sides.apart (e ▸ w.ct.low.self hp),hp⟩⟩

theorem left_high : Covers v C U p {b,c} :=
  w.sg.leftHead p w.sg.sides.first (w.ct.low.self w.sg.sides.first)

theorem right_high : Covers v C U s {a,c} :=
  w.sg.rightHead s w.sg.sides.second (w.ct.low.self w.sg.sides.second)

theorem witness {K : Finset G} (hK : ({l,m} : Finset G) ⊆ K) :
    ∃ i, FromPair v s P N i ∧ ∀ g ∈ C, v i g ≤ value v i K := by
  obtain ⟨i,hi,he⟩ := w.sg.initial
  have his : i ≠ s := fun h => hi (h.symm ▸ w.position.1)
  rw [← he] at hK
  exact ⟨i,w.vn.reach _ hi,fun g hg => (w.paid _ his g hg).trans
    (value_mono_of_nonnegative v w.ct.nn _ hK)⟩

theorem left_berth {Q : Finset G} (hQ : Covers v C U p Q) :
    Berth X T s Q (Covers v C U) := by
  obtain ⟨H,seats,ok⟩ := w.sg.original
  exact ⟨w.position.1,p,w.position.2,H,seats,hQ,fun i hi g hg => (ok i hi g hg).2⟩

theorem right_berth {Q : Finset G} (hQ : Covers v C U s Q) :
    Berth X T p Q (Covers v C U) := by
  obtain ⟨H,seats,ok⟩ := w.sg.original
  rw [erase_right_comm] at seats
  have hp := w.sg.sides.first
  have hs := mem_erase.mpr ⟨(mem_erase.mp w.position.2).1.symm,w.position.1⟩
  exact ⟨hp,s,hs,H,seats,hQ,fun i hi g hg => (ok i hi g hg).2⟩

theorem cover_below {K J : Finset G} (h : Covers v C U i K) (hi : i ∈ X)
    (heads : ∀ g ∈ J, Below v C z i (J.erase g)) : Total v C S J i K :=
  ⟨(floor_bill ((w.ct.charge _ hi _ h).at w.ct.cost) heads).1,(w.ct.charge _ hi _ h).2⟩

theorem total_below {t : I} {Q J : Finset G} (h : Berth X T t Q (Covers v C U))
    (heads : ∀ i ∈ X, ∀ g ∈ J, Below v C z i (J.erase g)) : Berth X T t Q (Total v C S J) :=
  h.map fun _ hi _ hk => w.cover_below hk hi (heads _ hi)

theorem y_bill {t : I} {Q : Finset G} (h : Berth X T t Q (Covers v C U)) :
    Berth X T t Q (Total v C S Y) :=
  w.total_below h (fun _ hi _ hg => w.ct.pool_heads hi hg)

end Table

omit [DecidableEq I] [Fintype I] [Fintype G] in
theorem head3 {B : Finset G → Prop} (h : ({a,b,c} : Finset G).card = 3)
    (bc : B {b,c}) (ac : B {a,c}) (ab : B {a,b}) :
    ∀ g ∈ ({a,b,c} : Finset G), B (({a,b,c} : Finset G).erase g) := by
  obtain ⟨hab,hac,hbc⟩ := three_ne h
  intro g hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with e | e | e
  · subst g; simpa [hab,hac] using bc
  · subst g; simpa [hab,hbc,erase_insert_of_ne] using ac
  subst g; simpa [hac,hbc,erase_insert_of_ne] using ab

omit [DecidableEq I] [Fintype I] [Fintype G] in
theorem head_insert {B : Finset G → Prop} (hg : g ∉ J) (old : B J)
    (new : ∀ f ∈ J, B (insert g (J.erase f))) :
    ∀ f ∈ insert g J, B ((insert g J).erase f) := by
  intro f hf
  rcases mem_insert.mp hf with rfl | hm
  · rwa [erase_insert hg]
  have hn : f ≠ g := fun h => hg (h ▸ hm)
  rw [erase_insert_of_ne hn.symm]
  exact new _ hm

#print axioms Table.facts
end EFXNPlusFive.FreeHole.Singles
