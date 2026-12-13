import EFXNPlusFive.CommonInnerHeadBank
import EFXNPlusFive.CommonTray

/-! Assemble the exact two-centre rack of [1447] §2. On the left the
mixed receipt has actually been upgraded to M; on the right the
alternate triple follows its true t path, which fixes m. Exactly
the old P atoms, omitted w and private label z remain in reserve. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O B : I → Finset G} {C : Finset G}
  {p t m i : I} {rank : I → ℕ} {h u g z w : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem stock_for_objection (hw : w ∈ O t) :
    let D := insert g ((O t).erase w)
    D ⊆ C ∧ w ∉ D ∧ Disjoint D (O m) ∧ Disjoint D (O p) ∧
    (O p ∪ O m ∪ D ∪ {w}) = C := by
  let D := insert g ((O t).erase w)
  have wC := (s.paid.active t (by simp)).2 hw
  have dC : D ⊆ C := insert_subset s.spare.mem ((erase_subset _ _).trans (s.paid.active t (by simp)).2)
  have wg : w ≠ g := fun eq => s.spare.free t (eq ▸ hw)
  have net : w ∉ D := by simp [D,wg]
  have dm : Disjoint D (O m) := by
    refine disjoint_left.mpr ?_
    intro x xD xm
    rcases mem_insert.mp xD with rfl|xt
    · exact s.spare.free _ xm
    exact (distinct s.paid).2.2 (s.paid.unique _ _ x (mem_of_mem_erase xt) xm)
  have dp : Disjoint D (O p) := by
    refine disjoint_left.mpr ?_
    intro x xD xp
    rcases mem_insert.mp xD with rfl|xt
    · exact s.spare.free _ xp
    exact (distinct s.paid).1 (s.paid.unique _ _ x xp (mem_of_mem_erase xt))
  refine ⟨dC,net,dm,dp,?_⟩
  ext x
  rw [s.pad_parts.cover x]
  simp only [mem_union,mem_insert,mem_erase,mem_singleton,s.topPair]
  constructor
  · rintro (((xp|(rfl|rfl))|(rfl|⟨_,xt⟩))|rfl)
    · exact Or.inl (Or.inr xp)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl xt)
    exact Or.inr (Or.inl hw)
  rintro ((rfl|xp)|xt|rfl|rfl)
  · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
  · exact Or.inl (Or.inl (Or.inl xp))
  · by_cases eq : x = w
    · exact Or.inr eq
    exact Or.inl (Or.inr (Or.inr ⟨eq,xt⟩))
  · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  exact Or.inl (Or.inr (Or.inl rfl))

theorem objection_rack (pose : Pose v O p t m (O m) (O m) B σ)
    (hm : Home v O t m) (bare : B p = {z}) (zC : z ∉ C)
    (hw : w ∈ O t) (hi : Home v O t i)
    (want : value v i (O i) < value v i (insert g ((O t).erase w)))
    (high : ∀ j, ¬ Home v O t j → value v j {h,g} ≤ value v j (B j))
    (mp : Home v O p m) (low : ∀ k, Home v O p k → value v k (O t) ≤ v k h) :
    ∃ A, Rack v (fun i => v i h) (insert g ((O t).erase w)) p m
      (insert z (insert w (O p))) A ∧
      (∀ j, ¬ Home v O t j → j ≠ p → A j = B j) ∧
      (∀ j, Home v O t j → j ≠ m → v j h ≤ value v j (A j)) ∧
      (∀ j, Other p m j → value v j (O j) ≤ value v j (A j)) ∧
      (∀ j, Other p m j → EFXNPlusFive.CommonOutside.Light C (insert g ((O t).erase w)) (A j)) := by
  classical
  let D := insert g ((O t).erase w)
  let J := outerStock v O t \ C
  let K := homeStock v O t \ C
  let F := insert z (insert w (O p))
  let L := swapIn B p ∅
  obtain ⟨dC,wd,dm,dp,part⟩ := s.stock_for_objection hw
  have pm := (distinct s.paid).2.1
  have tm := (distinct s.paid).2.2
  have pt := (distinct s.paid).1
  have pout : ¬ Home v O t p := fun path => pt (s.psource.no_entry path).symm
  have mC := (s.paid.active m (by simp)).2
  have pC := (s.paid.active p (by simp)).2
  have wC := (s.paid.active t (by simp)).2 hw
  have wz : w ≠ z := fun eq => zC (eq ▸ wC)
  have inv := pose.outer_inventory s.paid pout hm mC
  have zj : z ∈ J := by
    have present := (inv.image z).mpr ⟨p,pout,by simp [bare]⟩
    exact (mem_union.mp present).resolve_right (fun hx => zC (mC hx))
  have zk : z ∉ K := by
    intro inside
    obtain ⟨j,jOut,jz⟩ := (outerStock_exact z).mp (mem_sdiff.mp zj).1
    have here := (mem_sdiff.mp inside).1
    change z ∈ (univ.filter (Home v O t)).biUnion O at here
    obtain ⟨i,ih,iz⟩ := mem_biUnion.mp here
    exact jOut ((s.paid.unique _ _ z iz jz) ▸ (mem_filter.mp ih).2)
  have trim : (J ∪ O m) \ B p = J.erase z ∪ O m := by
    rw [bare]
    ext q; simp only [mem_union,mem_sdiff,mem_erase,mem_singleton]
    have no : q ∈ O m → q ≠ z := fun qx e => zC (e ▸ mC qx)
    tauto
  have lI : SideInventory (fun i => ¬ Home v O t i) L (J.erase z ∪ O m) := by
    have go := inv.replace (T:=∅) pout (disjoint_empty_left _)
    change SideInventory (fun i => ¬ Home v O t i) L (((J ∪ O m) \ B p) ∪ ∅) at go
    simpa [trim] using go
  obtain ⟨τ,route,fix,off⟩ := s.alt_root_perm hw hi want mp low
  let R := (swapIn (swapIn O t D) m ∅) ∘ τ
  have trimR := homeStock_after_roots s.paid pout hm (Or.inl ⟨rfl,rfl⟩ : Order t m t m)
  have rI : SideInventory (Home v O t) R (K ∪ D) := by
    have first : Disjoint D (homeStock v O t \ (O t ∪ O m)) := by
      rw [trimR]
      exact disjoint_left.mpr (fun q dq kq => (mem_sdiff.mp kq).2 (dC dq))
    have go := ((homeStock_exact (t:=t) s.paid).replace_two (.refl : Home v O t t)
      hm tm first (disjoint_empty_left _)).home_permute τ off
    simpa [R,trimR] using go
  have sep : Disjoint (J.erase z ∪ O m) (K ∪ D) := by
    refine disjoint_left.mpr ?_
    intro q l r
    rcases mem_union.mp l with jq|mq <;> rcases mem_union.mp r with kq|dq
    · have hq := (mem_sdiff.mp kq).1
      change q ∈ (univ.filter (Home v O t)).biUnion O at hq
      obtain ⟨l,ih,lq⟩ := mem_biUnion.mp hq
      obtain ⟨j,jo,jq⟩ := (outerStock_exact q).mp (mem_sdiff.mp (mem_of_mem_erase jq)).1
      exact jo ((s.paid.unique _ _ q lq jq) ▸ (mem_filter.mp ih).2)
    · exact (mem_sdiff.mp (mem_of_mem_erase jq)).2 (dC dq)
    · exact (mem_sdiff.mp kq).2 (mC mq)
    exact disjoint_left.mp dm dq mq
  have qM : w ∉ O m := fun yes => tm (s.paid.unique t m w hw yes)
  have qP : w ∉ O p := fun yes => pt (s.paid.unique p t w yes hw)
  have mP : Disjoint (O m) (O p) :=
    disjoint_left.mpr (fun x a b => pm (s.paid.unique p m x b a))
  have all : (J.erase z ∪ O m) ∪ (K ∪ D) = univ \ F := by
    ext q
    simp only [F,mem_union,mem_erase,mem_sdiff,mem_univ,true_and,mem_insert,not_or]
    constructor
    · rintro ((⟨qz,qj⟩|qm)|(qk|qd))
      · exact ⟨qz,fun eq => (mem_sdiff.mp qj).2 (eq.symm ▸ wC),fun yes => (mem_sdiff.mp qj).2 (pC yes)⟩
      · exact ⟨fun eq => zC (eq ▸ mC qm),fun eq => qM (eq ▸ qm),fun xp => disjoint_left.mp mP qm xp⟩
      · exact ⟨fun eq => zk (eq ▸ qk),fun eq => (mem_sdiff.mp qk).2 (eq.symm ▸ wC),
          fun yes => (mem_sdiff.mp qk).2 (pC yes)⟩
      exact ⟨fun eq => zC (eq ▸ dC qd),fun eq => wd ((congrArg (fun y => y ∈ D) eq).mp qd),fun xp => disjoint_left.mp dp qd xp⟩
    rintro ⟨qz,qw,qp⟩
    by_cases qc : q ∈ C
    · rw [← part] at qc
      simp only [mem_union,mem_singleton] at qc
      tauto
    obtain ⟨j,jq⟩ := s.paid.outside q qc
    by_cases hj : Home v O t j
    · exact Or.inr (Or.inl (mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,jq⟩,qc⟩))
    exact Or.inl (Or.inl ⟨qz,mem_sdiff.mpr ⟨(outerStock_exact q).mpr ⟨j,hj,jq⟩,qc⟩⟩)
  let A := splice v O L R t
  have blankP : A p = ∅ := by
    change splice v O L R t p = ∅
    rw [splice_outer pout]
    exact swapIn_self _ _ _
  have blankM : A m = ∅ := by
    change splice v O L R t m = ∅
    rw [splice_home hm]
    change swapIn (swapIn O t D) m ∅ (τ m) = ∅
    rw [fix,swapIn_self]
  have left_eq (j : I) (oj : ¬ Home v O t j) (jp : j ≠ p) : A j = B j :=
    (splice_outer oj).trans (swapIn_off _ jp)
  have atR (j : I) (hj : Home v O t j) (jm : j ≠ m) :
      R j = D ∧ j = i ∨ (R j = O (τ j) ∧ τ j ≠ t ∧ τ j ≠ m) := by
    have nm : τ j ≠ m := fun e => jm (τ.injective (e.trans fix.symm))
    change ((swapIn (swapIn O t D) m ∅) (τ j) = D ∧ j = i) ∨
      ((swapIn (swapIn O t D) m ∅) (τ j) = O (τ j) ∧ τ j ≠ t ∧ τ j ≠ m)
    rw [swapIn_off _ nm]
    by_cases at' : τ j = t
    · exact Or.inl ⟨by rw [at',swapIn_self],τ.injective (at'.trans route.endslot.symm)⟩
    exact Or.inr ⟨swapIn_off _ at',at',nm⟩
  have gainR (j : I) (hj : Home v O t j) (jm : j ≠ m) :
      value v j (O j) ≤ value v j (R j) := by
    rcases atR j hj jm with ⟨eq,rfl⟩|⟨eq,nt,nm⟩
    · rw [eq]; exact want.le
    rw [eq]
    have jt : j ≠ i := fun e => nt (e.symm ▸ route.endslot)
    rcases route.loose j jt with e|high
    · rw [e]
    exact high.le
  have rPrice (j : I) (hj : Home v O t j) (jm : j ≠ m) :
      Pays v (fun i => v i h) D j (value v j (R j)) := by
    rcases atR j hj jm with ⟨eq,rfl⟩|⟨eq,nt,nm⟩
    · rw [eq]
      exact ⟨(s.paid.paid j h s.highest.label).trans want.le,self_heads s.trial.nn _ _⟩
    have jt : j ≠ i := fun e => nt (e.symm ▸ route.endslot)
    have gain : value v j (O j) ≤ value v j (O (τ j)) := by
      rcases route.loose j jt with eq|high
      · rw [eq]
      exact high.le
    rw [eq]
    exact Pays.mono ⟨s.paid.paid j h s.highest.label,s.alt_heads_home hw j hj⟩ gain
  refine ⟨A,⟨pm,?_,?_,?_,?_,?_⟩,left_eq,?_,?_,?_⟩
  · intro x xf
    have hx : x ∈ (J.erase z ∪ O m) ∪ (K ∪ D) := by rw [all]; exact mem_sdiff.mpr ⟨mem_univ _,xf⟩
    have existsA : ∃ j, x ∈ A j := by
      rcases mem_union.mp hx with l|r
      · obtain ⟨j,jo,h⟩ := (lI.image x).mp l
        exact ⟨j,by change x ∈ splice v O L R t j; rwa [splice_outer jo]⟩
      obtain ⟨j,jh,h⟩ := (rI.image x).mp r
      exact ⟨j,by change x ∈ splice v O L R t j; rwa [splice_home jh]⟩
    obtain ⟨j,xj⟩ := existsA
    exact ⟨j,⟨fun eq => by rw [eq,blankP] at xj; simp at xj,
      fun eq => by rw [eq,blankM] at xj; simp at xj⟩,xj⟩
  · intro j _ x hx
    have belong : x ∈ (J.erase z ∪ O m) ∪ (K ∪ D) := by
      by_cases hj : Home v O t j
      · exact mem_union_right _ ((rI.image x).mpr ⟨j,hj,by change x ∈ splice v O L R t j at hx; rwa [splice_home hj] at hx⟩)
      exact mem_union_left _ ((lI.image x).mpr ⟨j,hj,by change x ∈ splice v O L R t j at hx; rwa [splice_outer hj] at hx⟩)
    rw [all] at belong
    exact (mem_sdiff.mp belong).2
  · exact fun i j _ _ x => splice_unique lI rI sep i j x
  · intro j jOther
    by_cases hj : Home v O t j
    · rw [show A j = R j from splice_home hj]
      rcases atR j hj jOther.2 with ⟨eq,_⟩|⟨eq,nt,nm⟩
      · exact Or.inl eq
      have τhome : Home v O t (τ j) := by
        by_contra o
        have same : τ j = j := τ.injective (off (τ j) o)
        exact o (same.symm ▸ hj)
      have np : τ j ≠ p := fun e => pout (e ▸ τhome)
      obtain ⟨x,_,same⟩ := s.paid.bare (τ j) (by simp [np,nt,nm])
      exact Or.inr (Or.inl ⟨x,eq.trans same⟩)
    rw [left_eq j hj jOther.1]
    by_cases jp : σ j = p
    · exact Or.inr (Or.inr ⟨h,u,(pose.left jp).trans s.topPair,fun _ => le_rfl,
        fun i => s.highest.best i u (mC (by rw [s.topPair]; simp))⟩)
    have jm : σ j ≠ m := fun e => pose.frozen.out hj (e.symm ▸ hm)
    obtain ⟨x,_,eq⟩ := pose.aside_mem s.paid hj jp jm
    exact Or.inr (Or.inl ⟨x,eq⟩)
  · intro j jOther
    by_cases hj : Home v O t j
    · rw [show A j = R j from splice_home hj]
      exact rPrice j hj jOther.2
    rw [left_eq j hj jOther.1]
    have oldp : Home v O p j := by
      rcases s.origins j with h|h|h
      · exact h
      · exact (hj h).elim
      exact (hj (hm.trans h)).elim
    exact ⟨(s.paid.paid j h s.highest.label).trans (pose.rise j),
      s.alt_heads_of_room hw j (low j oldp) (high j hj)⟩
  · intro j hj jm
    change v j h ≤ value v j (splice v O L R t j)
    rw [splice_home hj]
    exact (rPrice j hj jm).1
  · intro j hj
    by_cases home : Home v O t j
    · change value v j (O j) ≤ value v j (splice v O L R t j)
      rw [splice_home home]
      exact gainR j home hj.2
    rw [left_eq j home hj.1]
    exact pose.rise j
  intro j hj
  by_cases home : Home v O t j
  · rw [show A j = R j from splice_home home]
    rcases atR j home hj.2 with ⟨eq,_⟩|⟨eq,nt,nm⟩
    · exact Or.inl eq
    have τhome : Home v O t (τ j) := by
      by_contra o
      have same : τ j = j := τ.injective (off (τ j) o)
      exact o (same.symm ▸ home)
    have np : τ j ≠ p := fun e => pout (e ▸ τhome)
    obtain ⟨q,_,eq'⟩ := s.paid.bare (τ j) (by simp [np,nt,nm])
    exact Or.inr (Or.inr ⟨q,eq.trans eq'⟩)
  rw [left_eq j home hj.1]
  by_cases jp : σ j = p
  · have mm : (O m).card = 2 := by rw [s.topPair,card_pair s.hu]
    exact Or.inr (Or.inl ⟨by rw [pose.left jp]; exact mm,by rw [pose.left jp]; exact mC⟩)
  have jm : σ j ≠ m := fun e => pose.frozen.out home (e.symm ▸ hm)
  obtain ⟨q,_,eq⟩ := pose.aside_mem s.paid home jp jm
  exact Or.inr (Or.inr ⟨q,eq⟩)

end TwoLow
#print axioms TwoLow.stock_for_objection
#print axioms TwoLow.objection_rack
end EFXNPlusFive.CommonTopMenu
