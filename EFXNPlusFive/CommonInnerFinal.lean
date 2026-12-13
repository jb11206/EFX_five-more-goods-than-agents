import EFXNPlusFive.CommonInnerDispute

/-! The no-objection end of [1447]. The named private exterior label
really leaves its original current slot and goes bare to m; it is
not priced as an exposed head in the final map. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G}
  {p t m : I} {rank : I → ℕ} {h u g c e z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem inside_final (pose : Pose v O p t m {c,u} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (hm : Home v O t m)
    (bare : A p = {z}) (zC : z ∉ C)
    (zBig : value v m {h,g} ≤ v m z)
    (high : ∀ j, ¬ Home v O t j → value v j {h,g} ≤ value v j (A j))
    (tLow : ∀ j, Home v O p j → value v j (O t) ≤ v j h)
    (mReach : Home v O p m)
    (noR : ∀ j, Home v O t j → ∀ y ∈ O t, value v j (insert g ((O t).erase y)) ≤
      value v j (O j)) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  classical
  obtain ⟨xC,yC,x2,y2,xy,xt,yt,gx,gy,gt,part⟩ := s.mixed_split_stock pe ne
  let X : Finset G := {c,u}
  let Y : Finset G := {h,e}
  let T := insert g (O t)
  have Teq : T = insert g (O t) := rfl
  have Yeq : Y = {h,e} := rfl
  let J := outerStock v O t \ C
  let K := homeStock v O t \ C
  let L := swapIn A p Y
  let R := swapIn (swapIn O t T) m {z}
  have pout : ¬ Home v O t p := fun path =>
    (distinct s.paid).1 (s.psource.no_entry path).symm
  have tm := (distinct s.paid).2.2
  have tC : T ⊆ C := insert_subset s.spare.mem (s.paid.active t (by simp)).2
  have inv := pose.outer_inventory s.paid pout hm xC
  have zj : z ∈ J := by
    have present := (inv.image z).mpr ⟨p,pout,by simp [bare]⟩
    exact (mem_union.mp present).resolve_right (fun hx => zC (xC hx))
  have zk : z ∉ K := by
    intro inside
    obtain ⟨j,jOut,jz⟩ := (outerStock_exact z).mp (mem_sdiff.mp zj).1
    have here := (mem_sdiff.mp inside).1
    change z ∈ (univ.filter (Home v O t)).biUnion O at here
    obtain ⟨i,ih,iz⟩ := mem_biUnion.mp here
    exact jOut ((s.paid.unique _ _ z iz jz) ▸ (mem_filter.mp ih).2)
  have trim : (J ∪ X) \ A p = J.erase z ∪ X := by
    rw [bare]
    ext q; simp only [mem_union,mem_sdiff,mem_erase,mem_singleton]
    have no : q ∈ X → q ≠ z := fun qx e => zC (e ▸ xC qx)
    tauto
  have lI : SideInventory (fun i => ¬ Home v O t i) L (J.erase z ∪ X ∪ Y) := by
    have safe : Disjoint Y ((J ∪ X) \ A p) := by
      rw [trim]
      refine disjoint_left.mpr ?_
      intro q qy qold
      exact (mem_union.mp qold).elim (fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 (yC qy))
        (fun h => disjoint_left.mp xy h qy)
    have go := inv.replace pout safe
    rwa [trim] at go
  have trimR := homeStock_after_roots s.paid pout hm (Or.inl ⟨rfl,rfl⟩ : Order t m t m)
  have rI : SideInventory (Home v O t) R (K ∪ T ∪ {z}) := by
    have first : Disjoint T (homeStock v O t \ (O t ∪ O m)) := by
      rw [trimR]
      exact disjoint_left.mpr (fun q tq kq => (mem_sdiff.mp kq).2 (tC tq))
    have second : Disjoint ({z} : Finset G) ((homeStock v O t \ (O t ∪ O m)) ∪ T) := by
      rw [trimR]
      refine disjoint_left.mpr ?_
      intro q eq stock
      rw [mem_singleton.mp eq] at stock
      exact (mem_union.mp stock).elim zk (fun q => zC (tC q))
    have go := (homeStock_exact (t:=t) s.paid).replace_two (.refl : Home v O t t) hm tm first second
    rwa [trimR] at go
  have sep : Disjoint (J.erase z ∪ X ∪ Y) (K ∪ T ∪ {z}) := by
    refine disjoint_left.mpr ?_
    intro q l r
    simp only [mem_union,mem_singleton] at l r
    rcases l with (old|core)|y <;> rcases r with (kin|tt)|rfl
    · have h' := (mem_sdiff.mp kin).1
      change q ∈ (univ.filter (Home v O t)).biUnion O at h'
      obtain ⟨i,ih,iq⟩ := mem_biUnion.mp h'
      obtain ⟨j,jo,jq⟩ := (outerStock_exact q).mp (mem_sdiff.mp (mem_of_mem_erase old)).1
      exact jo ((s.paid.unique _ _ q iq jq) ▸ (mem_filter.mp ih).2)
    · exact (mem_sdiff.mp (mem_of_mem_erase old)).2 (tC tt)
    · exact (mem_erase.mp old).1 rfl
    · exact (mem_sdiff.mp kin).2 (xC core)
    · rcases mem_insert.mp tt with rfl|ot
      · exact gx core
      exact disjoint_left.mp xt core ot
    · exact zC (xC core)
    · exact (mem_sdiff.mp kin).2 (yC y)
    · rcases mem_insert.mp tt with rfl|ot
      · exact gy y
      exact disjoint_left.mp yt y ot
    exact zC (yC y)
  have full : (J.erase z ∪ X ∪ Y) ∪ (K ∪ T ∪ {z}) = univ := by
    ext q; simp only [T,mem_univ,iff_true,mem_union,mem_insert,mem_singleton]
    by_cases inside : q ∈ C
    · rw [← part] at inside
      simp only [mem_union,mem_singleton] at inside
      tauto
    by_cases qz : q = z
    · exact Or.inr (Or.inr qz)
    obtain ⟨i,iq⟩ := s.paid.outside q inside
    by_cases ih : Home v O t i
    · exact Or.inr (Or.inl (Or.inl
        (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ih⟩,iq⟩,inside⟩)))
    exact Or.inl (Or.inl (Or.inl (mem_erase.mpr
      ⟨qz,mem_sdiff.mpr ⟨(outerStock_exact q).mpr ⟨i,ih,iq⟩,inside⟩⟩)))
  let F := splice v O L R t
  have tt : F t = T := by
    change splice v O L R t t = T
    rw [splice_home (.refl : Home v O t t)]
    exact (swapIn_off _ tm).trans (swapIn_self _ _ _)
  have mm : F m = {z} := by
    change splice v O L R t m = {z}
    rw [splice_home hm]
    exact swapIn_self _ _ _
  have pp : F p = Y := by
    change splice v O L R t p = Y
    rw [splice_outer pout]
    exact swapIn_self _ _ _
  have floor (i : I) : v i h ≤ value v i (F i) := by
    by_cases it : i = t
    · subst i
      rw [tt]
      exact (s.paid.paid t h s.highest.label).trans (mono_value s.trial.nn _ (subset_insert _ _))
    by_cases im : i = m
    · subst i
      rw [mm]
      simpa only [value,sum_singleton] using
        (atom_le s.trial.nn m (show h ∈ ({h,g} : Finset G) by simp)).trans zBig
    by_cases ip : i = p
    · subst i
      rw [pp]
      exact atom_le s.trial.nn _ (by simp [Y])
    by_cases ih : Home v O t i
    · change v i h ≤ value v i (splice v O L R t i)
      rw [splice_home ih,show R i = O i from (swapIn_off _ im).trans (swapIn_off _ it)]
      exact s.paid.paid i h s.highest.label
    change v i h ≤ value v i (splice v O L R t i)
    rw [splice_outer ih,show L i = A i from swapIn_off _ ip]
    exact (s.paid.paid i h s.highest.label).trans (pose.rise i)
  have offShape (i : I) (it : i ≠ t) :
      (∃ q, F i = {q}) ∨ ((F i).card = 2 ∧ F i ⊆ C) := by
    by_cases im : i = m
    · subst i; exact Or.inl ⟨z,mm⟩
    by_cases ip : i = p
    · subst i; exact Or.inr ⟨by rwa [pp],by rwa [pp]⟩
    by_cases ih : Home v O t i
    · obtain ⟨q,_,eq⟩ := s.paid.bare i (by simp [ip,it,im])
      exact Or.inl ⟨q,(splice_home ih).trans ((swapIn_off _ im).trans ((swapIn_off _ it).trans eq))⟩
    have eqA : F i = A i := (splice_outer ih).trans (swapIn_off _ ip)
    by_cases si : σ i = p
    · have same : F i = X := eqA.trans (pose.left si)
      exact Or.inr ⟨by rwa [same],by rwa [same]⟩
    have sm : σ i ≠ m := fun e => pose.frozen.out ih (e.symm ▸ hm)
    obtain ⟨q,_,eq⟩ := pose.aside_mem s.paid ih si sm
    exact Or.inl ⟨q,eqA.trans eq⟩
  apply splice_lit (D:=T) (z:=h) (h:=h) (C:=C) lI rI sep full ?_ ?_ s.trial.nn s.highest.best ?_
  · intro i
    by_cases it : i = t
    · subst i; exact Or.inr tt
    rcases offShape i it with ⟨q,eq⟩|⟨two,_⟩
    · exact Or.inl (by change (F i).card ≤ 2; simp [eq])
    exact Or.inl two.le
  · intro i two
    change (F i).card = 2 at two
    by_cases it : i = t
    · subst i
      rw [tt,Teq,card_insert_of_notMem gt,s.triple] at two
      omega
    rcases offShape i it with ⟨q,eq⟩|⟨_,sub⟩
    · simp [eq] at two
    exact sub.trans (subset_insert _ _)
  intro i
  change v i h ≤ value v i (F i) ∧ v i h ≤ value v i (F i) ∧ Heads v i T (value v i (F i))
  refine ⟨floor i,floor i,?_⟩
  intro q qt
  by_cases it : i = t
  · subst i
    rw [tt]
    exact self_heads s.trial.nn _ _ q qt
  have at_m (i : I) (smallT : value v i (O t) ≤ v i h)
      (price : value v i {h,g} ≤ value v i (F i)) :
      value v i (T.erase q) ≤ value v i (F i) := by
    by_cases qg : q = g
    · subst q
      rw [Teq,erase_insert gt]
      exact smallT.trans (floor i)
    rw [Teq,erase_insert_of_ne (Ne.symm qg),value,sum_insert (fun e => gt (mem_of_mem_erase e))]
    have Hval : value v i ({h,g} : Finset G) = v i g + v i h := by
      rw [pair_comm h g,value,sum_insert (by simp [s.hg.symm]),sum_singleton]
    rw [Hval] at price
    exact (add_le_add (le_refl _) ((mono_value s.trial.nn _ (erase_subset _ _)).trans smallT)).trans price
  by_cases im : i = m
  · subst i
    apply at_m m (tLow m mReach)
    rw [mm]
    simpa only [value,sum_singleton] using zBig
  by_cases ip : i = p
  · subst i
    apply at_m p (tLow p .refl)
    rw [pp,Yeq,pair_comm h e,pair_comm h g]
    have ep : e ∈ O p := by rw [pe]; simp
    apply CommonOutside.swap_price s.hg.symm ?_ (s.spare_at_pair (by simp) s.pair ep)
    intro eq
    have em : e ∈ O m := eq.symm ▸ s.at_m
    exact (distinct s.paid).2.1 (s.paid.unique p m e ep em)
  by_cases ih : Home v O t i
  · have hold : F i = O i := (splice_home ih).trans ((swapIn_off _ im).trans (swapIn_off _ it))
    rw [hold]
    by_cases qg : q = g
    · subst q
      rw [Teq,erase_insert gt]
      exact s.tsource i
    rw [Teq,erase_insert_of_ne (Ne.symm qg)]
    exact noR i ih q ((mem_insert.mp qt).resolve_left qg)
  have hold : F i = A i := (splice_outer ih).trans (swapIn_off _ ip)
  have ipath : Home v O p i := by
    rcases s.origins i with p|t|m
    · exact p
    · exact (ih t).elim
    exact (ih (hm.trans m)).elim
  exact at_m i (tLow i ipath) (hold ▸ high i ih)

end TwoLow
#print axioms TwoLow.inside_final
end EFXNPlusFive.CommonTopMenu
