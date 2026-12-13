import EFXNPlusFive.CommonJoint

/-!
# The common-top joint selector: exclusion of 222 and ordinary returns

A common highest active atom h rules out the two-free triangle without
priority reversal. Every mixed request is dominated at its actual buyer
by h plus the same pad. Hence either both are free or the h-holder is
excluded as an origin of every such request. This leaves at most two
eligible origins, enough for a direct crossed-return contradiction.
-/
namespace EFXNPlusFive.CommonJoint

open Finset Early CommonTopRepair
open EFXNPlusFive.Quartet (Walk)

variable {I G : Type*} {v : I → G → ℝ} {C : Finset G}
    {P : Finset I} {B : I → Finset G} {rank : I → ℕ}
    {h x y : G} {p m t i : I}

structure Highest (v : I → G → ℝ) (C : Finset G) (h : G) : Prop where
  label : h ∈ C
  best : ∀ i z, z ∈ C → v i z ≤ v i h

variable [DecidableEq G]

theorem Highest.mixed (u : Highest v C h) {a x : G}
    (ha : a ∈ C) (ax : a ≠ x) (hx : h ≠ x) (i : I) :
    value v i {a,x} ≤ value v i {h,x} := by
  simp only [value,sum_insert (show a ∉ ({x} : Finset G) from
    fun e => ax (mem_singleton.mp e)),sum_insert (show h ∉ ({x} : Finset G) from
    fun e => hx (mem_singleton.mp e)),sum_singleton]
  exact add_le_add_left (u.best i a ha) _

theorem Request.pair {T : Finset G} (req : Request v B p x T i)
    (tc : T.card = 2) : ∃ a ∈ B p, a ≠ x ∧ T = {a,x} := by
  have h1 : (T.erase x).card = 1 := by rw [card_erase_of_mem req.new, tc]
  obtain ⟨a,he⟩ := card_eq_one.mp h1
  have hm : a ∈ T.erase x := by rw [he]; simp
  obtain ⟨ax,ha⟩ := mem_erase.mp hm
  refine ⟨a,(mem_insert.mp (req.localSub ha)).resolve_left ax,ax,?_⟩
  exact Eq.symm (eq_of_subset_of_card_le
    (insert_subset ha (singleton_subset_iff.mpr req.new)) (by rw [tc,card_pair ax]))

variable [Fintype I] [Fintype G] [DecidableEq I]
namespace Trial
variable (s : Trial v C rank P B)
include s

/-- Every mixed demand at a source pair has a distinct supplying source. -/
theorem offer_pair (src : Source v B p) (card : (B p).card = 2)
    (hx : x ∈ free B) :
    ∃ a ∈ B p, ∃ i, Request v B p x {a,x} i ∧ ¬ Walk (Arc v B) p i := by
  obtain ⟨T,i,req⟩ := s.get_request src hx
  obtain ⟨a,ha,_,rfl⟩ := req.pair (le_antisymm (req.bound.trans_eq card) req.size)
  exact ⟨a,ha,i,req,fun path =>
    not_lt_of_ge (s.no_local (s.source_active src) (s.free_in_core hx)
      (mem_free.mp hx) req.localSub req.size req.protectedHeads path) req.wants⟩

omit [DecidableEq I] in
theorem held_active (u : Highest v C h) (hm : h ∈ B m) : m ∈ P :=
  ((deck s.paid).where_active m hm).mp u.label

theorem no_h_request (u : Highest v C h) (hm : h ∈ B m) (hx : x ∈ free B)
    (path : Walk (Arc v B) m i) : value v i {h,x} ≤ value v i (B i) := by
  have hne : h ≠ x := fun e => mem_free.mp hx m (e ▸ hm)
  have sub : ({h,x} : Finset G) ⊆ insert x (B m) :=
    insert_subset (mem_insert_of_mem hm) (singleton_subset_iff.mpr (mem_insert_self _ _))
  have guard := pair_guard (insert_subset u.label
    (singleton_subset_iff.mpr (s.free_in_core hx))) (card_pair hne) s.paid.paid
  exact s.no_local (s.held_active u hm) (s.free_in_core hx)
    (mem_free.mp hx) sub (card_pair hne).ge guard path

theorem mixed_not_m (u : Highest v C h) (hm : h ∈ B m) (hx : x ∈ free B)
    (hp : p ∈ P) {a : G} (ha : a ∈ B p) (want : value v i (B i) < value v i {a,x}) :
    ¬ Walk (Arc v B) m i := by
  have ne : a ≠ x := fun e => mem_free.mp hx p (e ▸ ha)
  have ne' : h ≠ x := fun e => mem_free.mp hx m (e ▸ hm)
  exact fun path => not_lt_of_ge (s.no_h_request u hm hx path)
    (want.trans_le (u.mixed ((s.paid.active p hp).2 ha) ne ne' i))

/-- When the common top is free, even a single offer using a distinct
free atom is impossible: the two free atoms fund the buyer themselves. -/
theorem top_spare_no_pair (u : Highest v C h) (hh : h ∈ free B)
    (hx : x ∈ free B) (ne : h ≠ x) (src : Source v B p) (card : (B p).card = 2) :
    False := by
  obtain ⟨a,ha,j,req,_⟩ := s.offer_pair src card hx
  obtain ⟨r,rs,path⟩ := s.origin j
  have sub := insert_subset u.label (singleton_subset_iff.mpr (s.free_in_core hx))
  have dis (l : I) (_ : l ≠ r) : Disjoint ({h,x} : Finset G) (B l) := by
    apply disjoint_left.mpr
    intro z hz hm
    rcases mem_insert.mp hz with he|he
    · exact mem_free.mp hh l (he ▸ hm)
    exact mem_free.mp hx l (mem_singleton.mp he ▸ hm)
  have hax : a ≠ x := fun e => mem_free.mp hx p (e ▸ ha)
  exact not_lt_of_ge (s.no_return (s.source_active rs) sub (card_pair ne).ge dis
    (pair_guard sub (card_pair ne) s.paid.paid) path)
    (req.wants.trans_le (u.mixed ((s.paid.active p (s.source_active src)).2 ha) hax ne j))

/-- The only other source for a low pair offer must be the third
active row. This works whether the top sits in a pair or in the triple. -/
theorem low_offer (u : Highest v C h) (hm : h ∈ B m)
    (src : Source v B p) (card : (B p).card = 2) (hx : x ∈ free B) :
    ∃ t ∈ P, t ≠ p ∧ t ≠ m ∧ Source v B t ∧
      ∃ a ∈ B p, ∃ j, Request v B p x {a,x} j ∧ Walk (Arc v B) t j ∧
        ¬ Walk (Arc v B) p j ∧ ¬ Walk (Arc v B) m j ∧
        value v j (B j) < value v j {h,x} := by
  obtain ⟨a,ha,j,req,np⟩ := s.offer_pair src card hx
  obtain ⟨t,ts,path⟩ := s.origin j
  have hp := s.source_active src
  have nm := s.mixed_not_m u hm hx hp ha req.wants
  have hax : a ≠ x := fun e => mem_free.mp hx p (e ▸ ha)
  have hhx : h ≠ x := fun e => mem_free.mp hx m (e ▸ hm)
  exact ⟨t,s.source_active ts,fun e => np (e ▸ path),fun e => nm (e ▸ path),ts,
    a,ha,j,req,path,np,nm,req.wants.trans_le (u.mixed ((s.paid.active p hp).2 ha) hax hhx j)⟩

theorem three_labels (hp : p ∈ P) (ht : t ∈ P) (hm : m ∈ P)
    (pt : p ≠ t) (pm : p ≠ m) (tm : t ≠ m) : P = {p,t,m} := by
  classical
  symm
  apply eq_of_subset_of_card_le (insert_subset hp (insert_subset ht (singleton_subset_iff.mpr hm)))
  rw [s.paid.three,card_insert_of_notMem (by simp [pt,pm]),card_pair tm]

theorem low_source (_u : Highest v C h) (_hm : h ∈ B m) :
    ∃ p ∈ P, p ≠ m ∧ Source v B p := by
  obtain ⟨r,src,_⟩ := s.origin m
  by_cases hr : r = m
  · subst r
    obtain ⟨p,hp,ps,pm⟩ := s.distinct_source src
    exact ⟨p,hp,pm,ps⟩
  exact ⟨r,s.source_active src,hr,src⟩

/-- The inexpensive common-top replacement for the full two-free
triangle argument. In particular it works in the absence of a paid 222
foundation and does not use an objective from any other core. -/
theorem shape322 (u : Highest v C h) :
    (free B).card = 1 ∧ ∃ t ∈ P, (B t).card = 3 ∧ ∀ j ∈ P, j ≠ t → (B j).card = 2 := by
  rcases s.sizes with done|⟨free2,card⟩
  · exact done
  exfalso
  obtain ⟨x,y,xy,hxy⟩ := card_eq_two.mp free2
  have hx : x ∈ free B := hxy.symm ▸ mem_insert_self x ({y} : Finset G)
  have hy : y ∈ free B := hxy.symm ▸ mem_insert_of_mem (mem_singleton_self y)
  by_cases hh : h ∈ free B
  · obtain ⟨p,sp,_⟩ := s.origin (Classical.choose (card_pos.mp
      (show 0 < P.card by rw [s.paid.three]; decide)))
    by_cases he : h = x
    · exact s.top_spare_no_pair u hh hy (he.symm ▸ xy) sp (card p (s.source_active sp))
    exact s.top_spare_no_pair u hh hx he sp (card p (s.source_active sp))
  have held : ∃ m, h ∈ B m := by
    by_contra hn
    exact hh (mem_free.mpr (fun i hi => hn ⟨i,hi⟩))
  obtain ⟨m,hm⟩ := held
  obtain ⟨p,hp,pm,sp⟩ := s.low_source u hm
  obtain ⟨t,ht,tp,tm,st,a,_,i,rq,ti,_,_,_⟩ := s.low_offer u hm sp (card p hp) hx
  obtain ⟨r,hr,rt,rm,_,b,_,j,sq,rj,_,_,_⟩ := s.low_offer u hm st (card t ht) hy
  have he := s.three_labels hp ht (s.held_active u hm) tp.symm pm tm
  rw [he] at hr
  have rp := (mem_insert.mp hr).resolve_right (by simp [rt,rm])
  subst r
  exact s.no_cross hp ht tp.symm (s.free_in_core hx) (s.free_in_core hy) xy
    (mem_free.mp hx) (mem_free.mp hy) rq.localSub sq.localSub rq.size sq.size
    rq.protectedHeads sq.protectedHeads rj ti sq.wants rq.wants

/-- For a selected triple containing h, the other two packets are both
sources and each has a path to a strict h+spare buyer. -/
theorem high_triple_sources (u : Highest v C h) (hm : h ∈ B m)
    (mc : (B m).card = 3) (hx : x ∈ free B) :
    ∃ p t, P = {p,t,m} ∧ p ≠ t ∧ p ≠ m ∧ t ≠ m ∧
      (B p).card = 2 ∧ (B t).card = 2 ∧ Source v B p ∧ Source v B t ∧
      (∃ i, Walk (Arc v B) p i ∧ value v i (B i) < value v i {h,x}) ∧
      (∃ j, Walk (Arc v B) t j ∧ value v j (B j) < value v j {h,x}) := by
  obtain ⟨_,l,_,_,pairs⟩ := s.shape322 u
  have km := s.held_active u hm
  have ml : m = l := by
    by_contra hn
    have := pairs m km hn
    omega
  subst l
  obtain ⟨p,hp,pm,ps⟩ := s.low_source u hm
  obtain ⟨t,ht,tp,tm,ts,_,_,j,_,tj,_,_,wj⟩ := s.low_offer u hm ps (pairs p hp pm) hx
  obtain ⟨r,hr,rt,rm,_,_,_,i,_,ri,_,_,wi⟩ := s.low_offer u hm ts (pairs t ht tm) hx
  have he := s.three_labels hp ht km tp.symm pm tm
  rw [he] at hr
  have rp := (mem_insert.mp hr).resolve_right (by simp [rt,rm])
  exact ⟨p,t,he,tp.symm,pm,tm,pairs p hp pm,pairs t ht tm,ps,ts,⟨i,rp ▸ ri,wi⟩,⟨j,tj,wj⟩⟩

end Trial
#print axioms Trial.shape322
#print axioms Trial.high_triple_sources
end EFXNPlusFive.CommonJoint

