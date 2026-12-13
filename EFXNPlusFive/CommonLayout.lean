import EFXNPlusFive.CommonSource
import EFXNPlusFive.CommonTopPads

/-!
# Normalise the selected common top into a pair

A spare common maximum can be exchanged into a pair, keeping the same
priority maximum even if it ties with the displaced atom. A common top in
the triple would complete by the two actual mixed-demand paths [892].
-/
namespace EFXNPlusFive.CommonJoint

open Finset Early CommonTopRepair
open EFXNPlusFive.Quartet (Walk)
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P : Finset I} {B : I → Finset G}
  {rank : I → ℕ} {h u g : G} {p t m : I}

structure Layout (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (B : I → Finset G) (h u g : G) (p t m : I) : Prop where
  state : Trial v C rank {p,t,m} B
  top : Highest v C h
  spare : CommonTopMenu.Spare C B g
  high : B m = {h,u}
  ne : h ≠ u
  pair : (B p).card = 2
  triple : (B t).card = 3

namespace Trial
variable (s : Trial v C rank P B)
include s

omit [DecidableEq I] in
theorem spare (hg : g ∈ free B) (one : (free B).card = 1) :
    CommonTopMenu.Spare C B g := by
  refine ⟨s.free_in_core hg,mem_free.mp hg,?_⟩
  intro x _ ne
  by_contra h
  have hx : x ∈ free B := mem_free.mpr (fun i hi => h ⟨i,hi⟩)
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  rw [ha,mem_singleton] at hx hg
  exact ne (hx.trans hg.symm)

/-- Both strict requests in [892] are proved from the selector, not
assumed as a separate active-source premise. -/
theorem no_high_triple (top : Highest v C h) (hm : h ∈ B m)
    (mc : (B m).card = 3) : False := by
  obtain ⟨g,hg⟩ := s.nonempty_free
  obtain ⟨p,t,he,_,_,_,pc,tc,ps,ts,ph,th⟩ := s.high_triple_sources top hm mc hg
  have hs := s.spare hg (s.shape322 top).1
  have hc : ((B m).erase h).card = 2 := by rw [card_erase_of_mem hm,mc]
  obtain ⟨x,y,xy,hxy⟩ := card_eq_two.mp hc
  have hh : h ∉ ({x,y} : Finset G) := hxy ▸ notMem_erase h (B m)
  have hx : h ≠ x := fun e => hh (e.symm ▸ mem_insert_self _ _)
  have hy : h ≠ y := fun e => hh (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have htr : B m = {h,x,y} := by rw [← hxy,insert_erase hm]
  have hu : PaidThree v C {p,t,m} B := he ▸ s.paid
  exact s.no (CommonTopMenu.triple_menu s.nn hu hs htr hx hy xy pc tc top.best
    s.clear ps ts (fun _ path => s.no_h_request top hm hg path) th ph)

omit [DecidableEq I] in
theorem transfer {Q : I → Finset G} (new : PaidThree v C P Q)
    (gain : ∀ i, value v i (B i) ≤ value v i (Q i)) : Trial v C rank P Q := by
  have eq (i : I) : value v i (B i) = value v i (Q i) := by
    apply le_antisymm (gain i)
    exact le_of_not_gt (fun h => s.forbid ⟨P,new⟩ gain ⟨i,h⟩)
  refine ⟨⟨new,?_⟩,s.nn,s.pos,s.hex,s.no,s.no4⟩
  intro A ha i hi
  obtain ⟨j,hj,loss⟩ := s.best A ha i ((eq i).trans_lt hi)
  exact ⟨j,hj,loss.trans_eq (eq j)⟩

/-- Exchange the spare h for one arm of an actual pair; a weak Pareto
move is enough to return another maximum for the identical order. -/
theorem place_top (top : Highest v C h) :
    ∃ Q m, Trial v C rank P Q ∧ h ∈ Q m := by
  by_cases held : ∃ m, h ∈ B m
  · obtain ⟨m,hm⟩ := held
    exact ⟨B,m,s,hm⟩
  have freeh (i : I) : h ∉ B i := fun he => held ⟨i,he⟩
  obtain ⟨_,t,_,_,pairs⟩ := s.shape322 top
  obtain ⟨m,hm,mt⟩ := exists_mem_ne (show 1 < P.card by rw [s.paid.three]; decide) t
  obtain ⟨a,b,ab,hpair⟩ := card_eq_two.mp (pairs m hm mt)
  have ha : a ∈ B m := by rw [hpair]; simp
  have hb : b ∈ B m := by rw [hpair]; simp
  have hsb := (s.paid.active m hm).2 hb
  have hh : h ≠ b := fun he => freeh m (he.symm ▸ hb)
  have hsub : ({h,b} : Finset G) ⊆ insert h (B m) :=
    insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hb))
  have hc := insert_subset top.label (singleton_subset_iff.mpr hsb)
  let Q := swapIn B m {h,b}
  have k : Deck C P Q := (deck s.paid).change hm hc (card_pair hh).ge
    ((deck s.paid).local_disjoint freeh hsub)
  have qm : Q m = {h,b} := swapIn_self _ _ _
  have gain (i : I) : value v i (B i) ≤ value v i (Q i) := by
    by_cases he : i = m
    · rw [he,hpair,qm]
      exact top.mixed ((s.paid.active m hm).2 ha) ab hh m
    rw [show Q i = B i from swapIn_off _ he]
  have guard (j : I) : Guarded v B (Q j) := by
    by_cases he : j = m
    · rw [he,qm]
      exact pair_guard hc (card_pair hh) s.paid.paid
    rw [show Q j = B j from swapIn_off _ he]
    exact fun i => s.paid.efx i j
  have new := k.paid (v:=v) (fun i z hz => (s.paid.paid i z hz).trans (gain i))
    (fun i j z hz => (guard j i z hz).trans (gain i))
  exact ⟨Q,m,s.transfer new gain,by rw [qm];simp⟩

theorem layout (top : Highest v C h) :
    ∃ Q u g p t m, Layout v C rank Q h u g p t m := by
  obtain ⟨Q,m,r,hm⟩ := s.place_top top
  obtain ⟨one,t,ht,tc,rest⟩ := r.shape322 top
  have km := r.held_active top hm
  have mt : m ≠ t := fun e => r.no_high_triple top (e ▸ hm) tc
  have mc := rest m km mt
  obtain ⟨u,hu⟩ := card_eq_one.mp (show ((Q m).erase h).card = 1 by
    rw [card_erase_of_mem hm,mc])
  have mh : Q m = {h,u} := by rw [← hu,insert_erase hm]
  have hne : h ≠ u := fun e => notMem_erase h (Q m)
    (by rw [hu,mem_singleton]; exact e)
  have htm : 1 < (P.erase m).card := by rw [card_erase_of_mem km,r.paid.three]; decide
  obtain ⟨p,hp,pt⟩ := exists_mem_ne htm t
  obtain ⟨pm,kp⟩ := mem_erase.mp hp
  obtain ⟨g,hg⟩ := r.nonempty_free
  have hslots := r.three_labels kp ht km pt pm mt.symm
  exact ⟨Q,u,g,p,t,m,hslots ▸ r,top,r.spare hg one,mh,hne,rest p kp pt,tc⟩

end Trial

/-- A common top in any actual paid 222 or 322 start yields this fixed
pre-plain layout at the selected priority, unless an exit already exists. -/
theorem layout_or_exit (nn : ∀ i z, 0 ≤ v i z) (pos : ∀ i z, z ∈ C → 0 < v i z)
    (hex : Fintype.card G = Fintype.card I + 5) (top : Highest v C h)
    (start : PaidThree v C P B) (rank : I → ℕ) (inj : Function.Injective rank) :
    (∃ a : OwnerMap I G, IsEFX v a) ∨ (∃ C' P' B', PaidFour v C' P' B') ∨
    ∃ Q u g p t m, Layout v C rank Q h u g p t m := by
  classical
  by_cases done : ∃ a : OwnerMap I G, IsEFX v a
  · exact .inl done
  by_cases four : ∃ C' P' B', PaidFour v C' P' B'
  · exact .inr (.inl four)
  obtain ⟨A,Q,hq⟩ := select (v:=v) (C:=C) rank inj ⟨B,P,start⟩
  exact .inr (.inr ((show Trial v C rank A Q from ⟨hq,nn,pos,hex,done,four⟩).layout top))

#print axioms Trial.no_high_triple
#print axioms layout_or_exit
end EFXNPlusFive.CommonJoint

