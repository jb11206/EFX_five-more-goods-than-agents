import EFXNPlusFive.CommonTopOpposite

/-! The joint-selector obstruction from the third guarded triple,
and the true high-P entrance of [928] §2 and [939]. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}

omit [DecidableEq G] [Fintype I] [Fintype G] in
theorem Patch.swap (Y : Patch C P T H) : Patch C T P H :=
  ⟨Y.middle,Y.left,Y.right,fun y ht hp => Y.pt y hp ht,Y.th,Y.ph⟩

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem split_pair (size : P.card = 2) (ha : a ∈ P) :
    ∃ b, a ≠ b ∧ P = {a,b} := by
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (P.erase a).card = 1 by
    rw [card_erase_of_mem ha,size])
  have ba : b ≠ a := (mem_erase.mp (show b ∈ P.erase a by rw [hb];simp)).1
  exact ⟨b,ba.symm,by rw [← hb,insert_erase ha]⟩

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem plus_u (msrc : Source v O m) (i : I) (y : G) (hy : y ∈ C) :
    value v i {y,u} ≤ value v i (O i) := by
  have bound := major_pair L.trial.nn L.hu (L.highest.best i y hy)
  rw [← L.topPair] at bound
  exact bound.trans (msrc i)

theorem u_guard (msrc : Source v O m) (hz : z ∈ O t) :
    Early.Guarded v O (insert u ((O t).erase z)) := by
  have card : ((O t).erase z).card = 2 := by rw [card_erase_of_mem hz,L.triple]
  exact fun i => pad_heads L.trial.nn card (L.paid.efx i t z hz)
    (fun y hy => L.plus_u msrc i y ((L.paid.active t (by simp)).2 (mem_erase.mp hy).2))

theorem at_u : u ∈ O m := by rw [L.topPair]; simp

theorem off_u : u ∉ O t :=
  fun hu => (distinct L.paid).2.2 (L.paid.unique _ _ _ hu L.at_u)

theorem off_h : h ∉ O t :=
  fun hh => (distinct L.paid).2.2 (L.paid.unique _ _ _ hh L.at_m)

/-- All three arrangements in the V+u test, with their true leftovers.
In particular a common V is not counted twice by any arrangement. -/
theorem u_patches (hz : z ∈ O t) (ab : O p = {a,b}) :
    let D := insert u ((O t).erase z)
    Patch C D {h,z} (O p) ∧ Patch C D {a,g} {h,b} ∧ Patch C D {h,z} {a,g} := by
  let D := insert u ((O t).erase z)
  obtain ⟨pt,pm,tm⟩ := distinct L.paid
  have pa : a ∈ O p := by rw [ab];simp
  have pb : b ∈ O p := by rw [ab];simp
  have noP (y : G) (hy : y ∈ O p) : y ∉ O m ∧ y ∉ O t :=
    ⟨fun ym => pm (L.paid.unique _ _ _ hy ym),fun yt => pt (L.paid.unique _ _ _ hy yt)⟩
  have ub : u ∈ C := (L.paid.active m (by simp)).2 L.at_u
  have hc := L.highest.label
  have zc := (L.paid.active t (by simp)).2 hz
  have ac := (L.paid.active p (by simp)).2 pa
  have bc := (L.paid.active p (by simp)).2 pb
  have ag : a ≠ g := fun eq => L.spare.free p (eq ▸ pa)
  have hb : h ≠ b := fun eq => (noP b pb).1 (eq ▸ L.at_m)
  have an : a ≠ b := by
    intro eq
    have sz := L.pair
    rw [ab,eq,insert_eq_of_mem (mem_singleton_self b),card_singleton] at sz
    contradiction
  have dsize : 2 ≤ D.card := by
    have free : u ∉ (O t).erase z := fun hu => L.off_u (mem_erase.mp hu).2
    rw [show D = insert u ((O t).erase z) from rfl,card_insert_of_notMem free,
      card_erase_of_mem hz,L.triple]; decide
  have dsub : D ⊆ C := insert_subset ub
    ((erase_subset _ _).trans (L.paid.active t (by simp)).2)
  have Dp (y) (hy : y ∈ D) : y ∉ O p := by
    intro yp
    rcases mem_insert.mp hy with eq | hy
    · exact (noP y yp).1 (eq.symm ▸ L.at_u)
    · exact (noP y yp).2 (mem_erase.mp hy).2
  have Dh : h ∉ D := by
    intro hd;rcases mem_insert.mp hd with eq|h'
    · exact L.hu eq
    exact L.off_h (mem_erase.mp h').2
  have Dz : z ∉ D := by
    intro zd;rcases mem_insert.mp zd with eq|h'
    · exact L.off_u (eq ▸ hz)
    exact notMem_erase _ _ h'
  have Dg : g ∉ D := by
    intro gd;rcases mem_insert.mp gd with eq|h'
    · exact L.spare.free m (eq.symm ▸ L.at_u)
    exact L.spare.free t (mem_erase.mp h').2
  have DX (y) (hy : y ∈ D) : y ∉ ({h,z} : Finset G) :=
    fun h' => (mem_insert.mp h').elim (fun eq => Dh (eq ▸ hy))
      (fun hz' => Dz ((mem_singleton.mp hz') ▸ hy))
  have DY (y) (hy : y ∈ D) : y ∉ ({a,g} : Finset G) :=
    fun h' => (mem_insert.mp h').elim (fun eq => Dp _ hy (eq.symm ▸ pa))
      (fun hg => Dg ((mem_singleton.mp hg) ▸ hy))
  have XP (y) (hy : y ∈ ({h,z} : Finset G)) : y ∉ O p := by
    intro yp;rcases mem_insert.mp hy with eq|eq
    · exact (noP _ yp).1 (eq.symm ▸ L.at_m)
    exact (noP _ yp).2 ((mem_singleton.mp eq).symm ▸ hz)
  have Xg : g ∉ ({h,z} : Finset G) := by
    intro h'; rcases mem_insert.mp h' with eq|eq
    · exact L.hg eq.symm
    exact L.spare.free t ((mem_singleton.mp eq).symm ▸ hz)
  have xsize := (card_pair (L.not_top hz)).ge
  have xsub := insert_subset hc (singleton_subset_iff.mpr zc)
  have ysize := (card_pair ag).ge
  have ysub := insert_subset ac (singleton_subset_iff.mpr L.spare.mem)
  refine ⟨⟨⟨dsize,dsub⟩,⟨xsize,xsub⟩,L.paid.active p (by simp),DX,Dp,XP⟩,
    ⟨⟨dsize,dsub⟩,⟨ysize,ysub⟩,⟨(card_pair hb).ge,insert_subset hc (singleton_subset_iff.mpr bc)⟩,
      DY,?_,?_⟩,
    ⟨⟨dsize,dsub⟩,⟨xsize,xsub⟩,⟨ysize,ysub⟩,DX,DY,?_⟩⟩
  · intro y hy h'; rcases mem_insert.mp h' with eq|eq
    · exact Dh (eq ▸ hy)
    exact Dp _ hy ((mem_singleton.mp eq).symm ▸ pb)
  · intro y hy h'
    rcases mem_insert.mp hy with eq|eq <;> rcases mem_insert.mp h' with he|he
    · exact (noP _ pa).1 ((eq.symm.trans he).symm ▸ L.at_m)
    · exact an (eq.symm.trans (mem_singleton.mp he))
    · exact L.hg (he.symm.trans (mem_singleton.mp eq))
    · exact L.spare.free p ((mem_singleton.mp he).symm.trans (mem_singleton.mp eq) ▸ pb)
  · intro y hy h'; rcases mem_insert.mp h' with eq|eq
    · exact XP y hy (eq.symm ▸ pa)
    exact Xg ((mem_singleton.mp eq) ▸ hy)

/-- [928] §2. Every row buys V+u. Legs are chosen at the original
selector and the spare changes, never the covered core. -/
theorem third_guard (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) (i : I) :
    value v i (insert u ((O t).erase z)) ≤ value v i (O i) := by
  obtain ⟨⟨w,wb,mw,ntw⟩,_⟩ := L.opposite msrc hz bid mk
  obtain ⟨_,_,a,ha,j,tj,_,nmj,yb,_⟩ := L.layout.low_sources
  obtain ⟨b,_,ab⟩ := split_pair L.pair ha
  obtain ⟨dxp,dyb,dxy⟩ := L.u_patches hz ab
  have dg := L.u_guard msrc hz
  have xg (l : I) := (L.cross_old (L.mixed_if_source msrc) hz l).2.1
  have yg := pair_guard dyb.middle.2 (card_pair (show a ≠ g from
    fun e => L.spare.free p (e ▸ ha))) L.paid.paid
  have hb : h ≠ b := by
    intro eq
    have pb : b ∈ O p := by rw [ab]; simp
    exact (distinct L.paid).2.1 (L.paid.unique _ _ _ pb (eq ▸ L.at_m))
  have bg := pair_guard dyb.right.2 (card_pair hb) L.paid.paid
  have hbpay : value v p (O p) ≤ value v p {h,b} := by
    rw [ab]
    exact major_pair L.trial.nn hb (L.highest.best p a ((L.paid.active p (by simp)).2 ha))
  obtain ⟨σ,X⟩ := route L.trial.clear mw
  obtain ⟨τ,Y⟩ := route L.trial.clear tj
  obtain ⟨pt,pm,_⟩ := distinct L.paid
  apply le_of_not_gt
  intro high
  by_cases ti : Walk (Arrow v O) t i
  · obtain ⟨ρ,Z⟩ := route L.trial.clear ti
    have choice : Selected v C rank {m,t,p} O :=
      ⟨(show Order p m m p from Or.inr ⟨rfl,rfl⟩).paid L.paid,L.trial.best⟩
    exact two_counter choice dxp.swap (fun l => ⟨xg l,dg l,L.paid.efx l p⟩)
      X Z ntw (fix_source X L.psource pm.symm) (fix_source Z L.psource pt.symm)
      wb high.le le_rfl
  by_cases mi : Walk (Arrow v O) m i
  · obtain ⟨ρ,Z⟩ := route L.trial.clear mi
    have choice : Selected v C rank {t,m,p} O :=
      ⟨rotate_old (rotate_old L.paid),L.trial.best⟩
    exact two_counter choice dyb.swap (fun l => ⟨yg l,dg l,bg l⟩)
      Y Z nmj (fix_source Y L.psource pt.symm) (fix_source Z L.psource pm.symm)
      yb high.le hbpay
  have pi := (L.origins i).resolve_right (fun or' => or'.elim ti mi)
  obtain ⟨ρ,Z⟩ := route L.trial.clear pi
  have choice : Selected v C rank {p,m,t} O := ⟨tail_swap L.paid,L.trial.best⟩
  exact three_counter choice dxy (fun l => ⟨dg l,xg l,yg l⟩)
    Z X Y mi ti ntw high wb.le yb.le

theorem u_price (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) :
    v t u ≤ v t z := by
  have guard := L.third_guard msrc hz bid mk t
  have free : u ∉ (O t).erase z := fun hu => L.off_u (mem_erase.mp hu).2
  have total : value v t (O t) = v t z + value v t ((O t).erase z) := by
    simpa only [value,insert_erase hz] using
      (sum_insert (notMem_erase z (O t)) (f := v t))
  rw [total,value,sum_insert free] at guard
  exact le_of_add_le_add_right guard

theorem high_P (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) :
    max (value v t {h,z}) (value v t (insert g ((O t).erase z))) <
      value v t (O p) := by
  obtain ⟨_,y,hy,high⟩ := L.opposite msrc hz bid mk
  have bound : value v t {h,u} ≤ value v t {h,z} := by
    simp only [value,sum_insert (show h ∉ ({u} : Finset G) by simpa using L.hu),
      sum_insert (show h ∉ ({z} : Finset G) by simpa using L.not_top hz),sum_singleton]
    exact add_le_add_right (L.u_price msrc hz bid mk) _
  apply lt_of_not_ge
  intro low
  refine not_lt_of_ge (pad_heads L.trial.nn L.pair low ?_ y hy) high
  intro p' hp
  have cap := L.highest.best t p' ((L.paid.active p (by simp)).2 hp)
  exact (major_pair L.trial.nn L.hu cap).trans (bound.trans (le_max_left _ _))

#print axioms third_guard
#print axioms high_P

theorem U_core : insert u (insert g (O t)) ⊆ C :=
  insert_subset ((L.paid.active m (by simp)).2 L.at_u)
    (insert_subset L.spare.mem (L.paid.active t (by simp)).2)

theorem U_pairs (msrc : Source v O m)
    (i : I) (a : G) (ha : a ∈ insert u (insert g (O t)))
    (b : G) (hb : b ∈ insert u (insert g (O t))) :
    value v i {a,b} ≤ value v i (O i) := by
  have ca := L.U_core ha
  have cb := L.U_core hb
  rcases mem_insert.mp ha with e|ha
  · rw [e,pair_comm];exact L.plus_u msrc i b cb
  rcases mem_insert.mp hb with e|hb
  · rw [e];exact L.plus_u msrc i a ca
  have gp := (L.first_cut (L.mixed_if_source msrc)).2.2
  rcases mem_insert.mp ha with e|ha
  · rw [e]
    rcases mem_insert.mp hb with e|hb
    · rw [e,insert_eq_of_mem (mem_singleton_self g),value,sum_singleton]
      exact L.paid.paid i g L.spare.mem
    · rw [pair_comm];exact gp i b hb
  rcases mem_insert.mp hb with e|hb
  · rw [e];exact gp i a ha
  exact (mono_value L.trial.nn i (insert_subset ha (singleton_subset_iff.mpr hb))).trans
    (L.tsource i)

theorem P_pairs (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k)
    (a : G) (ha : a ∈ insert u (insert g (O t)))
    (b : G) (hb : b ∈ insert u (insert g (O t))) :
    value v t {a,b} < value v t (O p) := by
  have high := L.high_P msrc hz bid mk
  have bound (l : G) (hl : l ∈ insert u (insert g (O t))) (d : G)
      (hd : d = u ∨ d = z) : value v t {l,d} ≤ value v t {h,z} := by
    have cap := L.highest.best t l (L.U_core hl)
    rcases hd with e|e
    · rw [e]
      apply (major_pair L.trial.nn L.hu cap).trans
      simp only [value,sum_insert (show h ∉ ({u} : Finset G) by simpa using L.hu),
        sum_insert (show h ∉ ({z} : Finset G) by simpa using L.not_top hz),sum_singleton]
      exact add_le_add_right (L.u_price msrc hz bid mk) _
    rw [e];exact major_pair L.trial.nn (L.not_top hz) cap
  have split (l : G) (hl : l ∈ insert u (insert g (O t))) :
      (l = u ∨ l = z) ∨ l ∈ insert g ((O t).erase z) := by
    rcases mem_insert.mp hl with e|h'
    · exact Or.inl (Or.inl e)
    rcases mem_insert.mp h' with e|h'
    · exact Or.inr (mem_insert.mpr (Or.inl e))
    by_cases e : l = z
    · exact Or.inl (Or.inr e)
    exact Or.inr (mem_insert_of_mem (mem_erase.mpr ⟨e,h'⟩))
  apply lt_of_le_of_lt _ high
  rcases split b hb with e|h'
  · exact (bound a ha b e).trans (le_max_left _ _)
  rcases split a ha with e|h''
  · rw [pair_comm]; exact (bound b hb a e).trans (le_max_left _ _)
  exact (mono_value L.trial.nn t (insert_subset h'' (singleton_subset_iff.mpr h'))).trans
    (le_max_right _ _)

/-- All price premises of the high-P omission, without a Hall or
tight-class instance. The P and U sets here are the physical packets
of the initial selector. -/
theorem high_start (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) :
    let U := insert u (insert g (O t))
    (∀ i a, a ∈ U → ∀ b ∈ U, value v i {a,b} ≤ value v i (O i)) ∧
    v t h < value v t (O p) ∧
    (∀ a ∈ U, ∀ b ∈ U, value v t {a,b} < value v t (O p)) ∧
    (∀ i, value v i (insert u ((O t).erase z)) ≤ value v i (O i)) ∧
    (∃ i, value v i (O i) < value v i {h,z} ∧
      Walk (Arrow v O) m i ∧ ¬ Walk (Arrow v O) t i) := by
  have low := atom_le L.trial.nn t (show h ∈ ({h,z} : Finset G) by simp)
  exact ⟨L.U_pairs msrc,(low.trans (le_max_left _ _)).trans_lt (L.high_P msrc hz bid mk),
    L.P_pairs msrc hz bid mk,L.third_guard msrc hz bid mk,(L.opposite msrc hz bid mk).1⟩

#print axioms high_start
end TwoLow

end
end EFXNPlusFive.CommonTopMenu

