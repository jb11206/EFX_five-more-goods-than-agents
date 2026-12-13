import EFXNPlusFive.CommonTopPads
import EFXNPlusFive.CommonSource

/-! [908] §2: the first genuinely disputed triple after mixed payments.
Subsets and deletion prices refer to the very same selected map O. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint

noncomputable section
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G} {rank : I → ℕ}
variable {p t m i : I} {h g u x z : G}

/-- Original inputs after the two low sources have been found. -/
structure TwoLow (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g : G) : Prop where
  trial : Trial v C rank {p,t,m} O
  highest : Highest v C h
  topPair : O m = {h,u}
  pair : (O p).card = 2
  triple : (O t).card = 3
  psource : Source v O p
  tsource : Source v O t
  free : g ∈ Early.free O

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem paid : PaidThree v C {p,t,m} O := L.trial.paid

theorem hu : h ≠ u := by
  have bound := (L.paid.active m (by simp)).1
  intro eq
  rw [L.topPair,eq,insert_eq_of_mem (mem_singleton_self u),card_singleton] at bound
  exact (by decide : ¬ 2 ≤ 1) bound

theorem at_m : h ∈ O m := by rw [L.topPair];simp

theorem hg : h ≠ g := fun e => Early.mem_free.mp L.free m (e ▸ L.at_m)

theorem spare : Spare C O g := by
  have size := (L.trial.shape322 L.highest).1
  have zero := Early.mem_free.mp L.free
  refine ⟨L.trial.free_in_core L.free,zero,?_⟩
  intro y _ ne
  by_contra miss
  have yf : y ∈ Early.free O := Early.mem_free.mpr (fun j hj => miss ⟨j,hj⟩)
  exact ne (card_le_one.mp size.le _ yf _ L.free)

theorem shut_m : Shut v O m {h,g} :=
  fun _ path => L.trial.no_h_request L.highest L.at_m L.free path

theorem buyer : Wants v O t {h,g} := by
  obtain ⟨r,hr,rp,rm,_,_,_,k,_,path,_,_,bid⟩ :=
    L.trial.low_offer L.highest L.at_m L.psource L.pair L.free
  have rt : r = t := by simpa [rp,rm] using hr
  exact ⟨k,rt ▸ path,bid⟩

theorem mixed_if_source (src : Source v O m) :
    ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i) :=
  mixed_of_source L.trial.nn L.paid L.topPair L.hu L.highest.best src

/-- The p, t and m source origins are exhaustive. No claim is made
that all three active packets are sources. -/
theorem origins (i : I) :
    Walk (Arrow v O) p i ∨ Walk (Arrow v O) t i ∨ Walk (Arrow v O) m i := by
  obtain ⟨r,src,path⟩ := L.trial.origin i
  have hr := L.trial.source_active src
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with e|e|e
  · exact Or.inl (e ▸ path)
  · exact Or.inr (Or.inl (e ▸ path))
  · exact Or.inr (Or.inr (e ▸ path))

theorem shut_x (hx : x ∈ O t) : Shut v O t {x,g} := by
  have ht : t ∈ ({p,t,m} : Finset I) := by simp
  have diff : x ≠ g := fun e => L.spare.free t (e ▸ hx)
  have sub : ({x,g} : Finset G) ⊆ insert g (O t) :=
    insert_subset (mem_insert_of_mem hx) (singleton_subset_iff.mpr (mem_insert_self _ _))
  have guard := pair_guard (insert_subset ((L.paid.active t ht).2 hx)
    (singleton_subset_iff.mpr L.spare.mem)) (card_pair diff) L.paid.paid
  exact fun _ path => L.trial.no_local ht L.spare.mem L.spare.free sub (card_pair diff).ge
    guard path

/-- Any unpaid g+x request, even without the u-mixed assumption,
comes from the p region outside both the t and m cones. -/
theorem pair_location (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g}) :
    Walk (Arrow v O) p i ∧ ¬ Walk (Arrow v O) t i ∧ ¬ Walk (Arrow v O) m i ∧
    value v i (O i) < value v i {h,g} := by
  have hc := (L.paid.active t (by simp)).2 hx
  have big := bid.trans_le (major_pair L.trial.nn L.hg (L.highest.best i x hc))
  have nt := fun path => not_lt_of_ge (L.shut_x hx i path) bid
  have nm := fun path => not_lt_of_ge (L.shut_m i path) big
  exact ⟨(L.origins i).resolve_right (fun h' => h'.elim nt nm),nt,nm,big⟩

theorem first_cut (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i)) :
    Shut v O p {h,g} ∧ (∃ x ∈ insert u (O p),
        max (value v m (O t)) (value v m {h,g}) < value v m ((insert u (O p)).erase x)) ∧
      ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i) := by
  have result := (pair_menu L.trial.nn L.paid L.spare L.topPair L.hu L.pair
    mixed L.trial.clear L.psource L.tsource L.shut_m L.buyer).resolve_left L.trial.no
  refine ⟨result.1,result.2,?_⟩
  intro i x hx
  apply le_of_not_gt
  intro bid
  obtain ⟨path,_,_,big⟩ := L.pair_location hx bid
  exact not_lt_of_ge (result.1 i path) big

/-- T with z physically removed, and the actual spare g inserted. -/
theorem alternate_guard
    (gp : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (hz : z ∈ O t) :
    Early.Guarded v O (insert g ((O t).erase z)) := by
  have card : ((O t).erase z).card = 2 := by rw [card_erase_of_mem hz,L.triple]
  exact fun i => pad_heads L.trial.nn card (L.paid.efx i t z hz)
    (fun x hx => gp i x (mem_erase.mp hx).2)

theorem alternate_shut
    (gp : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (hz : z ∈ O t) : Shut v O t (insert g ((O t).erase z)) := by
  have ng : g ∉ (O t).erase z := fun hg => L.spare.free t (mem_erase.mp hg).2
  have card : 2 ≤ (insert g ((O t).erase z)).card := by
    rw [card_insert_of_notMem ng,card_erase_of_mem hz,L.triple]; decide
  exact fun _ path => L.trial.no_local (r := t) (by simp) L.spare.mem L.spare.free
    (insert_subset_insert g (erase_subset _ _)) card (L.alternate_guard gp hz) path

theorem alternate_buyer :
    ∃ z ∈ O t, ∃ i, value v i (O i) < value v i (insert g ((O t).erase z)) := by
  have bad := L.trial.no_append (r := t) (by simp) L.spare.mem L.spare.free
    (L.trial.pos _ _ L.spare.mem) L.trial.nn
  unfold Early.Guarded at bad
  push Not at bad
  obtain ⟨i,z,hz,gt⟩ := bad
  have gz : g ≠ z := by
    intro eq
    rw [← eq,erase_insert (L.spare.free t)] at gt
    exact not_lt_of_ge (L.tsource i) gt
  rw [erase_insert_of_ne gz] at gt
  exact ⟨z,(mem_insert.mp hz).resolve_left gz.symm,i,gt⟩

theorem alternate_prices
    (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hz : z ∈ O t) (bid : value v i (O i) < value v i (insert g ((O t).erase z))) :
    ¬ Walk (Arrow v O) t i ∧ (Walk (Arrow v O) p i ∨ Walk (Arrow v O) m i) ∧
      v i h < value v i ((O t).erase z) ∧ v i z < v i g := by
  obtain ⟨shut,_,gp⟩ := L.first_cut mixed
  have nt : ¬ Walk (Arrow v O) t i := fun path =>
    not_lt_of_ge (L.alternate_shut gp hz i path) bid
  have origin : Walk (Arrow v O) p i ∨ Walk (Arrow v O) m i :=
    (L.origins i).imp_right (fun x => x.resolve_left nt)
  have hg : value v i {h,g} ≤ value v i (O i) := origin.elim (shut i) (L.shut_m i)
  have ng : g ∉ (O t).erase z := fun hg => L.spare.free t (mem_erase.mp hg).2
  have plus : value v i (insert g ((O t).erase z)) = v i g + value v i ((O t).erase z) :=
    sum_insert ng
  have total : value v i (O t) = v i z + value v i ((O t).erase z) := by
    simpa only [value, insert_erase hz] using
      (sum_insert (notMem_erase z (O t)) (f := v i))
  have expensive := hg.trans_lt bid
  have dear := (L.tsource i).trans_lt bid
  rw [plus,total] at dear
  rw [plus,value,sum_insert (show h ∉ ({g} : Finset G) by simpa using L.hg),
      sum_singleton,add_comm (v i h)] at expensive
  exact ⟨nt,origin,lt_of_add_lt_add_left expensive,lt_of_add_lt_add_right dear⟩

/-- Price loss under a physical swap, with strict inequality only
if the two singleton prices are distinct at the owner. -/
theorem own_price {r : I} (hz : z ∈ O r)
    (safe : value v r (insert g ((O r).erase z)) ≤ value v r (O r)) :
    v r g ≤ v r z := by
  have ng : g ∉ (O r).erase z := fun hg => L.spare.free r (mem_erase.mp hg).2
  have total : value v r (O r) = v r z + value v r ((O r).erase z) := by
    simpa only [value, insert_erase hz] using
      (sum_insert (notMem_erase z (O r)) (f := v r))
  rw [total,value,sum_insert ng] at safe
  exact le_of_add_le_add_right safe

theorem spare_at_pair {r : I} (hr : r ∈ ({p,t,m} : Finset I))
    (pair : (O r).card = 2) (hz : z ∈ O r) : v r g ≤ v r z := by
  have ng : g ∉ (O r).erase z := fun hg => L.spare.free r (mem_erase.mp hg).2
  have card : (insert g ((O r).erase z)).card = 2 := by
    rw [card_insert_of_notMem ng,card_erase_of_mem hz,pair]
  have sub := insert_subset_insert g (erase_subset z (O r))
  have inC := sub.trans (insert_subset L.spare.mem (L.paid.active _ hr).2)
  exact L.own_price hz (L.trial.no_local hr L.spare.mem L.spare.free sub card.ge
    (pair_guard inC card L.paid.paid) .refl)

theorem spare_prices
    (gp : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i)) :
    (∀ z ∈ O t, v t g ≤ v t z) ∧ (∀ z ∈ O p, v p g ≤ v p z) ∧ v m g ≤ v m u :=
  ⟨fun _ hz => L.own_price hz (L.alternate_shut gp hz t .refl),
    fun _ hz => L.spare_at_pair (by simp) L.pair hz,
    L.spare_at_pair (r := m) (by simp) (by rw [L.topPair,card_pair L.hu])
      (by rw [L.topPair]; simp)⟩

theorem strict_spare_prices
    (gp : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (generic : ∀ i, Function.Injective (v i)) :
    (∀ z ∈ O t, v t g < v t z) ∧ (∀ z ∈ O p, v p g < v p z) ∧ v m g < v m u := by
  obtain ⟨ht,hp,hm⟩ := L.spare_prices gp
  have strict (r : I) (x : G) (hx : x ∈ O r) (pay : v r g ≤ v r x) : v r g < v r x :=
    lt_of_le_of_ne pay (fun eq => L.spare.free r ((generic r eq).symm ▸ hx))
  exact ⟨fun z hz => strict t z hz (ht z hz),fun z hz => strict p z hz (hp z hz),
    strict m u (by rw [L.topPair];simp) hm⟩

/-- The genuinely disputed triple guaranteed by [908] §2. -/
theorem disputed (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i)) :
    ∃ z ∈ O t, ∃ i, Early.Guarded v O (insert g ((O t).erase z)) ∧
      value v i (O i) < value v i (insert g ((O t).erase z)) ∧
      ¬ Walk (Arrow v O) t i ∧ (Walk (Arrow v O) p i ∨ Walk (Arrow v O) m i) ∧
      v i h < value v i ((O t).erase z) ∧ v i z < v i g := by
  obtain ⟨z,hz,i,bid⟩ := L.alternate_buyer
  exact ⟨z,hz,i,L.alternate_guard (L.first_cut mixed).2.2 hz,bid,L.alternate_prices mixed hz bid⟩

end TwoLow

#print axioms TwoLow.disputed
#print axioms TwoLow.pair_location
#print axioms TwoLow.strict_spare_prices

omit [DecidableEq I] [Fintype I] [Fintype G] in
/-- Recut T and h+g by moving the one physical z into h+z. -/
theorem crossed {P T : Finset G} (S : Parts C P T {h,g}) (hz : z ∈ T) (hg : h ≠ g) :
    Parts C (insert g (T.erase z)) {h,z} P := by
  have hT : h ∉ T := fun h' => S.th h h' (by simp)
  have zg : z ≠ g := fun he => S.th z hz (by rw [he];simp)
  refine ⟨?_,?_,?_,?_⟩
  · intro y
    rw [S.cover]
    simp only [mem_insert,mem_singleton,mem_erase]
    constructor
    · rintro (hp|ht|hh|he)
      · exact Or.inr (Or.inr hp)
      · by_cases yz : y = z
        · exact Or.inr (Or.inl (Or.inr yz))
        exact Or.inl (Or.inr ⟨yz,ht⟩)
      · exact Or.inr (Or.inl (Or.inl hh))
      · exact Or.inl (Or.inl he)
    · rintro ((he|⟨_,ht⟩)|(hh|he)|hp)
      · exact Or.inr (Or.inr (Or.inr he))
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr (Or.inl hh))
      · exact Or.inr (Or.inl (he.symm ▸ hz))
      · exact Or.inl hp
  · intro y hy
    rcases mem_insert.mp hy with eq|h'
    · rw [eq];simp [hg.symm,zg.symm]
    obtain ⟨ne,ht⟩ := mem_erase.mp h'
    simp [ne,show y ≠ h from fun he => hT (he ▸ ht)]
  · intro y hy hp
    rcases mem_insert.mp hy with e|he
    · exact S.ph y hp (by rw [e]; simp)
    · exact S.pt y hp (mem_erase.mp he).2
  · intro y hy hp
    rcases mem_insert.mp hy with e|he
    · exact S.ph y hp (by rw [e]; simp)
    · exact S.pt y hp ((mem_singleton.mp he).symm ▸ hz)

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem pad_parts : Parts C (insert u (O p)) (O t) {h,g} := by
  have ug : u ≠ g := fun e => L.spare.free m (by rw [L.topPair,← e]; simp)
  have small : Parts (insert g (O m)) {u} ∅ {h,g} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro y; rw [L.topPair]; simp only [mem_insert,mem_singleton,notMem_empty,false_or,
        or_left_comm,or_comm]
    · intro y _; simp
    · intro y hy; rw [mem_singleton.mp hy]; simp [L.hu.symm,ug]
    · intro y hy; simp at hy
  simpa only [union_comm (O p) {u},singleton_union,union_empty]
    using parts_of_old L.paid L.spare small

theorem not_top (hz : z ∈ O t) : h ≠ z :=
  fun e => (distinct L.paid).2.2 (L.paid.unique t m h (e.symm ▸ hz) L.at_m)

theorem head_at_m
    (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i)) (hz : z ∈ O t) :
    Buys v (insert g ((O t).erase z)) {h,z} (insert u (O p)) m
      (value v m (insert u (O p))) := by
  obtain ⟨x,_,high⟩ := (L.first_cut mixed).2.1
  have bound := high.le.trans (mono_value L.trial.nn m (erase_subset x (insert u (O p))))
  have cover := (le_max_left _ _).trans bound
  have hg := (le_max_right _ _).trans bound
  have cap := (atom_le L.trial.nn m (show h ∈ ({h,g} : Finset G) by simp)).trans hg
  refine ⟨pad_heads L.trial.nn ?_ ?_ ?_,
    pair_heads L.trial.nn cap ((L.highest.best m z ((L.paid.active t (by simp)).2 hz)).trans cap),
    self_heads L.trial.nn m _⟩
  · rw [card_erase_of_mem hz,L.triple]
  · exact (mono_value L.trial.nn m (erase_subset z (O t))).trans cover
  · intro y hy
    have cy := L.highest.best m y ((L.paid.active t (by simp)).2 (mem_erase.mp hy).2)
    exact (major_pair L.trial.nn L.hg cy).trans hg

/-- The exact obstruction at t, assuming an actual p path avoiding m. -/
theorem t_obstruction {σ : Equiv.Perm I}
    (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hz : z ∈ O t) (bid : value v i (O i) < value v i (insert g ((O t).erase z)))
    (path : Route (Arrow v O) p i σ) (avoid : σ m = m) :
    value v t {h,z} < value v t ((O t).erase z) ∨
      ∃ y ∈ insert u (O p), value v t {h,z} < value v t ((insert u (O p)).erase y) := by
  have ft : σ t = t := by
    by_contra ne
    exact (distinct L.paid).1 (L.tsource.no_entry (path.along t ne).1)
  have gp := (L.first_cut mixed).2.2
  have htz := L.not_top hz
  by_cases big : value v t {h,z} < value v t ((O t).erase z)
  · exact Or.inl big
  right
  by_contra no
  have q : Heads v t (insert u (O p)) (value v t {h,z}) :=
    fun y hy => le_of_not_gt (fun h' => no ⟨y,hy,h'⟩)
  apply L.trial.no
  apply one_path L.trial.nn L.paid (crossed L.pad_parts hz L.hg) _ path ft avoid bid.le _
    (L.head_at_m mixed hz)
  · intro r
    exact ⟨L.alternate_guard gp hz r,
      pair_heads L.trial.nn (L.paid.paid r h L.highest.label)
        (L.paid.paid r z ((L.paid.active t (by simp)).2 hz)),
      pad_heads L.trial.nn L.pair (L.psource r) (mixed r)⟩
  · refine ⟨pad_heads L.trial.nn ?_ (le_of_not_gt big) ?_,self_heads L.trial.nn t _,q⟩
    · rw [card_erase_of_mem hz,L.triple]
    · intro y hy
      have ycap := L.highest.best t y ((L.paid.active t (by simp)).2 (mem_erase.mp hy).2)
      apply (major_pair L.trial.nn L.hg ycap).trans
      have cheap := (L.spare_prices gp).1 z hz
      simp only [value,sum_insert (show h ∉ ({g} : Finset G) by simpa using L.hg),
        sum_insert (show h ∉ ({z} : Finset G) by simpa using htz),sum_singleton]
      exact add_le_add_right cheap _

theorem t_price {σ : Equiv.Perm I}
    (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hz : z ∈ O t) (bid : value v i (O i) < value v i (insert g ((O t).erase z)))
    (path : Route (Arrow v O) p i σ) (avoid : σ m = m) :
    v t h < value v t ((O t).erase z) := by
  apply lt_of_not_ge
  intro low
  have old : value v t (O t) ≤ value v t {h,z} := by
    have total : value v t (O t) = v t z + value v t ((O t).erase z) := by
      simpa only [value,insert_erase hz] using
        (sum_insert (notMem_erase z (O t)) (f := v t))
    rw [total,add_comm]
    have sum : value v t {h,z} = v t h + v t z := by
      simp only [value,sum_insert (show h ∉ ({z} : Finset G) by simpa using L.not_top hz),
        sum_singleton]
    rw [sum]; exact add_le_add_left low _
  rcases L.t_obstruction mixed hz bid path avoid with over|⟨y,hy,over⟩
  · exact not_lt_of_ge ((L.paid.efx t t z hz).trans old) over
  · exact not_lt_of_ge ((pad_heads L.trial.nn L.pair (L.psource t) (mixed t) y hy).trans old) over

theorem source_price (msrc : Source v O m)
    (hz : z ∈ O t) (bid : value v i (O i) < value v i (insert g ((O t).erase z)))
    (pi : Walk (Arrow v O) p i) :
    v t h < value v t ((O t).erase z) := by
  obtain ⟨σ,path⟩ := route L.trial.clear pi
  have fix : σ m = m := by
    by_contra ne
    exact (distinct L.paid).2.1 (msrc.no_entry (path.along m ne).1)
  exact L.t_price (L.mixed_if_source msrc) hz bid path fix

end TwoLow

#print axioms TwoLow.t_obstruction
#print axioms TwoLow.t_price
#print axioms TwoLow.source_price

end
end EFXNPlusFive.CommonTopMenu

