import EFXNPlusFive.OneSideMixedOffer

/-!
# Closing the mixed obstruction

Choose an actual centre placement and follow a strict source to its
holder. The Hall exchange and the retained-price cap make any such
pure source safe to pad. If the centre is itself a source, both of
its physical k-heads are bought, so pad that centre instead.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops Early

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]

namespace Scene
variable {s : Scene I G} {i a q : I} {c : I → G} {z : G} {V : I → Finset G}

theorem Offer.centre_guard (o : Offer s) (b : Board o.N s.M (insert s.k s.B) c)
    (clear : Quartet.Clear (Board.Step o.u s.M c)) (ha : a ∈ s.M) (he : c a = s.k)
    (p : Placed s q a o.r (o.fav a) z (o.charge c) V) (i : I) (hi : i ∈ s.M) :
    o.u i s.k ≤ o.charge c i := by
  obtain ⟨r,hs,path⟩ := Quartet.source_path clear a
  have hr : r ∈ s.M := by
    have hkeep (x : I) (w : Quartet.Walk (Board.Step o.u s.M c) r x) : x ∈ s.M → r ∈ s.M := by
      induction w with
      | refl => exact id
      | tail _ e ih => exact fun _ => ih e.1
    exact hkeep _ path ha
  have hguard (j) (hj : j ∈ s.M) : o.u j (c r) ≤ o.charge c j := by
    rw [o.inner hj]
    exact le_of_not_gt (fun h => hs j ⟨hj,hr,h⟩)
  rcases mem_insert.mp (b.mem hr) with eq | hg
  · rw [← eq]; exact hguard i hi
  have hR : ∀ i j, Board.Step o.u s.M c i j → j ∈ s.M ∧ c j ∈ o.N i := by
    intro i j e
    exact ⟨e.2.1,o.allowed.mpr ((o.allowed.mp (b.edge _ e.1)).trans e.2.2.le)⟩
  have swap := Board.exchange b o.h_seats (fun h => s.Bpure h s.kmem)
    (fun h => s.Bpure h s.hmem) s.zones.diff.symm hr hg ha he clear path hR
  exfalso
  apply p.no_bare (s.Bpure hg)
  intro j
  by_cases hj : j ∈ s.M
  · rw [← o.pure hg]; exact hguard j hj
  rw [o.outer hj]; exact o.protected_export hg swap j hj

theorem Offer.impossible (o : Offer s) : False := by
  obtain ⟨c,b,clear⟩ := o.best
  obtain ⟨a,ha,he⟩ := b.get (mem_insert_self _ _)
  have hpatch := o.patch b ha he
  obtain ⟨q,hq⟩ := s.zones.nonempty
  obtain ⟨z,hz,_⟩ := Scene.pad o.pad (o.good a)
  obtain ⟨V,p⟩ := hpatch.place hq o.pad (o.good a) hz
  have hbuy (i) (x) (hx : x ∈ s.U.erase o.r) : value s.v i {s.k,x} ≤ value s.v i (V i) := by
    apply le_trans _ (p.bound i)
    by_cases hi : i ∈ s.M
    · have h := o.centre_guard b clear ha he p i hi
      rw [o.kprice] at h
      exact ((o.excellent i).choose_spec.2 x hx).trans h
    rw [o.outer hi]
    exact s.off_M o.row o.low o.pair (mem_of_mem_erase hx)
      (disjoint_left.mp o.apart hx) hi
  apply p.no_guard
  intro i
  rw [p.second]
  have hz' := mem_of_mem_erase hz
  have hzd := (mem_erase.mp hz).1
  have hlow : value s.v i {z,o.fav a} ≤ value s.v i (V i) := by
    have hs : ({z,o.fav a} : Finset G) ⊆ s.U :=
      insert_subset (mem_of_mem_erase hz') (singleton_subset_iff.mpr (mem_of_mem_erase (o.good a)))
    exact ((s.low_head (Or.inr hs) (card_pair hzd) i).trans (hpatch.dom _)).trans (p.bound _)
  intro g hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · apply le_trans _ (hbuy i _ (o.good a))
    apply value_mono_of_nonnegative _ s.nn
    intro x hx
    exact (mem_insert.mp (mem_of_mem_erase hx)).resolve_left (mem_erase.mp hx).1
  · apply le_trans _ hlow
    apply value_mono_of_nonnegative _ s.nn
    intro x hx
    simp only [mem_erase,mem_insert,mem_singleton] at hx ⊢
    tauto
  · apply le_trans _ (hbuy i _ hz')
    apply value_mono_of_nonnegative _ s.nn
    intro x hx
    simp only [mem_erase,mem_insert,mem_singleton] at hx ⊢
    tauto

theorem impossible (s : Scene I G) : False := by
  obtain ⟨o⟩ := s.offer
  exact o.impossible
end Scene

variable {v : I → G → ℝ} {C U Y : Finset G} {h : G} {s : I}
    {P D Z : Finset I} {W : I → Finset G} {f : I → G}

theorem Crossing.no_release (x : Crossing v C f W D Z Y U) (d : SideRank v C D f h)
    (w : Cap222 v C (C \ univ.image f) P W) (hs : f s ≠ h)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i)) (h8 : C.card = 8)
    (no : ¬∃ a, IsEFX v a) (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (release : ∃ J ⊆ Y, J.card = 2 ∧ ∃ i, value v i (W i) ≤ value v i J) : False := by
  obtain ⟨T,_,y⟩ := x.minimal d
  obtain ⟨R,t,b,u⟩ := y.counter w d.tops hv h8 no no4
  obtain ⟨J,hJ,h2,i,hi⟩ := release
  obtain ⟨_,he⟩ := u.old_pair w.paid d.tops hv generic hJ h2 hi
  obtain ⟨X,M,z⟩ := y.zones d hs
  exact Scene.impossible (I := I) (G := G)
    ⟨v,C,f,W,P,D,T,Y,U,R,t,b,X,M,h,f s,hv,generic,h8,no,no4,d.tops,w,u,z,
      by rw [he]; exact hJ,by rw [he]; exact h2⟩

#print axioms Scene.Offer.impossible
#print axioms Crossing.no_release
end EFXNPlusFive.OneSide
