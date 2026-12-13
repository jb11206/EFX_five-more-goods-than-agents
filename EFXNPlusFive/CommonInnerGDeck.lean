import EFXNPlusFive.CommonInnerFourBank

/-! Real two-centre bank for a G-pair placement. The reserve holds
only the unused core atoms and the old private label. The other arm
and original mixed pair may have quite different old prices. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G}
  {p t m k : I} {rank : I → ℕ} {h u g y c e z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem g_bank_core (pe : O p = {c,e}) (ne : c ≠ e) (yt : y ∈ O t) :
    let G0 : Finset G := {y,g}
    let J0 : Finset G := {c,u}
    let F0 := insert h (insert e ((O t).erase y))
    G0.card = 2 ∧ J0.card = 2 ∧ F0.card = 4 ∧
      G0 ⊆ C ∧ J0 ⊆ C ∧ F0 ⊆ C ∧
      Disjoint G0 J0 ∧ Disjoint G0 F0 ∧ Disjoint J0 F0 ∧
      G0 ∪ J0 ∪ F0 = C := by
  classical
  let G0 : Finset G := {y,g}
  let J0 : Finset G := {c,u}
  let F0 := insert h (insert e ((O t).erase y))
  have cp : c ∈ O p := by rw [pe];simp
  have ep : e ∈ O p := by rw [pe];simp
  have um : u ∈ O m := by rw [s.topPair];simp
  have hc := s.highest.label
  have yC := (s.paid.active t (by simp)).2 yt
  have cC := (s.paid.active p (by simp)).2 cp
  have eC := (s.paid.active p (by simp)).2 ep
  have uC := (s.paid.active m (by simp)).2 um
  have gC := s.spare.mem
  have yg : y ≠ g := fun eq => s.spare.free t (eq ▸ yt)
  have cu : c ≠ u := fun eq => (distinct s.paid).2.1 (s.paid.unique _ _ c cp (eq.symm ▸ um))
  have he : h ≠ e := fun eq => (distinct s.paid).2.1 (s.paid.unique _ _ e ep (eq ▸ s.at_m))
  have ht : h ∉ O t := fun yes => (distinct s.paid).2.2 (s.paid.unique _ _ h yes s.at_m)
  have et : e ∉ O t := fun yes => (distinct s.paid).1 (s.paid.unique _ _ e ep yes)
  have ct : c ∉ O t := fun yes => (distinct s.paid).1 (s.paid.unique _ _ c cp yes)
  have ut : u ∉ O t := fun yes => (distinct s.paid).2.2 (s.paid.unique _ _ u yes um)
  have ch : c ≠ h := fun eq => (distinct s.paid).2.1 (s.paid.unique _ _ c cp (eq.symm ▸ s.at_m))
  have ue : u ≠ e := fun eq => (distinct s.paid).2.1 (s.paid.unique _ _ e ep (eq ▸ um))
  have free : ∀ i, g ∉ O i := s.spare.free
  have cardF : F0.card = 4 := by
    change (insert h (insert e ((O t).erase y))).card = 4
    have hNot : h ∉ insert e ((O t).erase y) := by
      intro yes
      exact (mem_insert.mp yes).elim he (fun e => ht (mem_of_mem_erase e))
    have eNot : e ∉ (O t).erase y := fun q => et (mem_of_mem_erase q)
    rw [card_insert_of_notMem hNot,card_insert_of_notMem eNot,card_erase_of_mem yt,s.triple]
  refine ⟨card_pair yg,card_pair cu,cardF,by simp [insert_subset,yC,gC],
    by simp [insert_subset,cC,uC],?_,?_,?_,?_,?_⟩
  · exact insert_subset hc (insert_subset eC ((erase_subset _ _).trans (s.paid.active t (by simp)).2))
  · refine disjoint_left.mpr ?_
    intro x a b
    simp only [mem_insert,mem_singleton] at a b
    rcases a with rfl|rfl <;> rcases b with eq|eq
    · exact ct (eq ▸ yt)
    · exact ut (eq ▸ yt)
    · exact free p (eq.symm ▸ cp)
    exact free m (eq.symm ▸ um)
  · refine disjoint_left.mpr ?_
    intro x a b
    simp only [mem_insert,mem_singleton] at a b
    rcases a with rfl|rfl <;> rcases b with eq|eq|yes
    · exact ht (eq ▸ yt)
    · exact et (eq ▸ yt)
    · exact (mem_erase.mp yes).1 rfl
    · exact free m (eq.symm ▸ s.at_m)
    · exact free p (eq.symm ▸ ep)
    exact free t (mem_of_mem_erase yes)
  · refine disjoint_left.mpr ?_
    intro x a b
    simp only [mem_insert,mem_singleton] at a b
    rcases a with rfl|rfl <;> rcases b with eq|eq|yes
    · exact ch eq
    · exact ne eq
    · exact ct (mem_of_mem_erase yes)
    · exact s.hu eq.symm
    · exact ue eq
    exact ut (mem_of_mem_erase yes)
  ext x
  rw [s.pad_parts.cover x]
  simp only [pe,mem_union,mem_insert,mem_singleton,mem_erase]
  by_cases eq : x = y
  · subst x; simp [yt]
  tauto

end TwoLow
#print axioms TwoLow.g_bank_core
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G}
  {p t m k : I} {rank : I → ℕ} {h u g y c e z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem g_bank (pose : Pose v O p t m {y,g} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (yt : y ∈ O t) (hm : Home v O t m)
    (hk : Home v O t k) (bid : value v k (O k) < value v k {c,u})
    (bare : A p = {z}) (zC : z ∉ C) (priv : ∀ j, j ≠ p → v j z ≤ value v j (O j)) :
    ∃ B R, FourBank v (insert z C) (insert z (insert h (insert e ((O t).erase y)))) C R B p m ∧
      (∀ j, ¬ Home v O t j → j ≠ p → B j = A j) ∧
      (∀ j, Other p m j → value v j (O j) ≤ value v j (B j)) := by
  classical
  let X : Finset G := {y,g}
  let Y : Finset G := {c,u}
  let F := insert h (insert e ((O t).erase y))
  let J := outerStock v O t \ C
  let K := homeStock v O t \ C
  obtain ⟨x2,y2,fc,xC,yC,fC,xy,xf,yf,part⟩ := s.g_bank_core pe ne yt
  have tm := (distinct s.paid).2.2
  have pt := (distinct s.paid).1
  have pout : ¬ Home v O t p := fun path => pt (s.psource.no_entry path).symm
  have cp : c ∈ O p := by rw [pe];simp
  have ⟨_,noM,_⟩ := s.mixed_buyer cp bid
  obtain ⟨τ,path⟩ := route s.trial.clear hk
  have fix : τ m = m := by
    by_contra moved
    exact noM (path.along m moved).2
  have off (i : I) (out : ¬ Home v O t i) : τ i = i := by
    by_contra moved
    exact out (path.along i moved).1
  have keepH (i : I) (inH : Home v O t i) : Home v O t (τ i) := by
    by_contra out
    have e0 : τ i = i := τ.injective (off (τ i) out)
    exact out (e0.symm ▸ inH)
  let L := swapIn A p ∅
  let right := (swapIn (swapIn O t Y) m ∅) ∘ τ
  let B := splice v O L right t
  have inv := pose.outer_inventory s.paid pout hm xC
  have zj : z ∈ J :=
    (mem_union.mp ((inv.image z).mpr ⟨p,pout,by simp [bare]⟩)).resolve_right (fun hx => zC (xC hx))
  have zk : z ∉ K := by
    intro hz
    have hz' := (mem_sdiff.mp hz).1
    change z ∈ (univ.filter (Home v O t)).biUnion O at hz'
    obtain ⟨i,ih,iz⟩ := mem_biUnion.mp hz'
    obtain ⟨j,jOut,jz⟩ := (outerStock_exact z).mp (mem_sdiff.mp zj).1
    exact jOut ((s.paid.unique _ _ z iz jz) ▸ (mem_filter.mp ih).2)
  have trimL : (J ∪ X) \ A p = J.erase z ∪ X := by
    rw [bare]
    ext a; simp only [mem_union,mem_sdiff,mem_erase,mem_singleton]
    have no : a ∈ X → a ≠ z := fun h e => zC (e ▸ xC h)
    tauto
  have lI : SideInventory (fun i => ¬ Home v O t i) L (J.erase z ∪ X) := by
    have go := inv.replace (T:=∅) pout (disjoint_empty_left _)
    change SideInventory (fun i => ¬ Home v O t i) L (((J ∪ X) \ A p) ∪ ∅) at go
    simpa [trimL] using go
  have trimR := homeStock_after_roots s.paid pout hm (Or.inl ⟨rfl,rfl⟩ : Order t m t m)
  have rI : SideInventory (Home v O t) right (K ∪ Y) := by
    have sc : Disjoint Y (homeStock v O t \ (O t ∪ O m)) := by
      rw [trimR]
      exact disjoint_left.mpr (fun a aY aK => (mem_sdiff.mp aK).2 (yC aY))
    have go := ((homeStock_exact (t:=t) s.paid).replace_two
      (.refl : Home v O t t) hm tm sc (disjoint_empty_left _)).home_permute τ off
    simpa [right,trimR] using go
  have sep : Disjoint (J.erase z ∪ X) (K ∪ Y) := by
    refine disjoint_left.mpr ?_
    intro a l r
    rcases mem_union.mp l with ja|xa <;> rcases mem_union.mp r with ka|ya
    · have h := (mem_sdiff.mp ka).1
      change a ∈ (univ.filter (Home v O t)).biUnion O at h
      obtain ⟨i,ih,ia⟩ := mem_biUnion.mp h
      obtain ⟨j,jOut,jz⟩ := (outerStock_exact a).mp (mem_sdiff.mp (mem_of_mem_erase ja)).1
      exact jOut ((s.paid.unique _ _ a ia jz) ▸ (mem_filter.mp ih).2)
    · exact (mem_sdiff.mp (mem_of_mem_erase ja)).2 (yC ya)
    · exact (mem_sdiff.mp ka).2 (xC xa)
    exact disjoint_left.mp xy xa ya
  have disF : Disjoint ((J.erase z ∪ X) ∪ (K ∪ Y)) (insert z F) := by
    refine disjoint_left.mpr ?_
    intro a both bad
    rcases mem_insert.mp bad with rfl|hold
    · rcases mem_union.mp both with l|r
      · exact (mem_union.mp l).elim (fun l => (mem_erase.mp l).1 rfl) (fun l => zC (xC l))
      exact (mem_union.mp r).elim zk (fun r => zC (yC r))
    rcases mem_union.mp both with l|r
    · exact (mem_union.mp l).elim (fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 (fC hold))
        (fun h => disjoint_left.mp xf h hold)
    exact (mem_union.mp r).elim (fun h => (mem_sdiff.mp h).2 (fC hold))
      (fun h => disjoint_left.mp yf h hold)
  have left_eq (i : I) (io : ¬ Home v O t i) (ip : i ≠ p) : B i = A i :=
    (splice_outer io).trans (swapIn_off _ ip)
  have p_empty : B p = ∅ := (splice_outer pout).trans (swapIn_self _ _ _)
  have m_empty : B m = ∅ := by
    change splice v O L right t m = ∅
    rw [splice_home hm]
    change swapIn (swapIn O t Y) m ∅ (τ m) = ∅
    rw [fix,swapIn_self]
  have rk : right k = Y := by
    change swapIn (swapIn O t Y) m ∅ (τ k) = Y
    rw [path.endslot,swapIn_off _ tm,swapIn_self]
  let j := σ.symm p
  have jp : j ≠ p := by
    intro eq
    have sp : σ p = p := σ.eq_symm_apply.mp eq.symm
    have e0 := (pose.left sp).symm.trans bare
    exact zC (xC (e0.symm ▸ mem_singleton_self _))
  have jo : ¬ Home v O t j := by
    intro hi
    exact pout ((pose.frozen _ hi).symm.trans (σ.apply_symm_apply _) ▸ hi)
  have jm : j ≠ m := fun eq => jo (eq.symm ▸ hm)
  have jk : j ≠ k := fun eq => jo (eq.symm ▸ hk)
  have kp : k ≠ p := fun eq => pout (eq ▸ hk)
  have km : k ≠ m := fun eq => noM (eq.symm ▸ (.refl : Home v O m m))
  let active : Finset I := {j,k}
  have bk : B k = Y := (splice_home hk).trans rk
  have bj : B j = X := (left_eq j jo jp).trans (pose.left (σ.apply_symm_apply _))
  have gain (i : I) (other : Other p m i) : value v i (O i) ≤ value v i (B i) := by
    by_cases home : Home v O t i
    · by_cases ik : i = k
      · subst i; rw [bk]; exact bid.le
      have nt : τ i ≠ t := fun e => ik (τ.injective (e.trans path.endslot.symm))
      have nm : τ i ≠ m := fun e => other.2 (τ.injective (e.trans fix.symm))
      change value v i (O i) ≤ value v i (splice v O L right t i)
      rw [splice_home home]
      change value v i (O i) ≤ value v i (swapIn (swapIn O t Y) m ∅ (τ i))
      rw [swapIn_off _ nm,swapIn_off _ nt]
      rcases path.loose i ik with eq|want
      · rw [eq]
      exact want.le
    rw [left_eq i home other.1]
    exact pose.rise i
  refine ⟨B,active,⟨(distinct s.paid).2.1,?_,?_,card_pair jk,?_,?_,?_,?_,?_,?_⟩,left_eq,gain⟩
  · simp [active,jp.symm,kp.symm]
  · simp [active,jm.symm,km.symm]
  · intro i hi
    simp only [active,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · rw [bj]; exact ⟨x2,xC.trans (subset_insert _ _)⟩
    rw [bk]; exact ⟨y2,yC.trans (subset_insert _ _)⟩
  · intro i other noActive
    have ij : i ≠ j := fun e => noActive (by simp [active,e])
    have ik : i ≠ k := fun e => noActive (by simp [active,e])
    by_cases home : Home v O t i
    · have nt : τ i ≠ t := fun e => ik (τ.injective (e.trans path.endslot.symm))
      have nm : τ i ≠ m := fun e => other.2 (τ.injective (e.trans fix.symm))
      have np : τ i ≠ p := fun e => pout (e ▸ keepH i home)
      obtain ⟨q,qc,eq⟩ := s.paid.bare (τ i) (by simp [nt,nm,np])
      have h : B i = {q} := by
        change splice v O L right t i = {q}
        rw [splice_home home]
        change swapIn (swapIn O t Y) m ∅ (τ i) = {q}
        rw [swapIn_off _ nm,swapIn_off _ nt,eq]
      have qSide : q ∈ K := by
        have real : right i = {q} := (splice_home (L:=L) (R:=right) home).symm.trans h
        have y := (rI.image q).mpr ⟨i,home,by rw [real];simp⟩
        exact (mem_union.mp y).resolve_right (fun qy => qc (yC qy))
      have qz : q ≠ z := fun e => zk (e ▸ qSide)
      exact ⟨q,by simp [qz,qc],h⟩
    have np : σ i ≠ p := fun e => ij (σ.eq_symm_apply.mpr e)
    have nm : σ i ≠ m := fun e => pose.frozen.out home (e.symm ▸ hm)
    obtain ⟨q,qc,eq⟩ := pose.aside_mem s.paid home np nm
    have qz : q ≠ z := by
      intro e
      have duplicate : z ∈ A i := by simp [eq,e]
      exact other.1 (inv.unique i p home pout z duplicate (by simp [bare]))
    exact ⟨q,by simp [qz,qc],(left_eq i home other.1).trans eq⟩
  · intro i other x cx
    have here := gain i other
    rcases mem_insert.mp cx with rfl|hx
    · exact (priv i other.1).trans here
    exact (s.paid.paid i x hx).trans here
  · exact fun i j _ _ x hx hy => splice_unique lI rI sep i j x hx hy
  · intro i other
    refine disjoint_left.mpr ?_
    intro a mem bad
    have inStock : a ∈ (J.erase z ∪ X) ∪ (K ∪ Y) := by
      by_cases hi : Home v O t i
      · change a ∈ splice v O L right t i at mem
        rw [splice_home hi] at mem
        exact mem_union_right _ ((rI.image a).mpr ⟨i,hi,mem⟩)
      change a ∈ splice v O L right t i at mem
      rw [splice_outer hi] at mem
      exact mem_union_left _ ((lI.image a).mpr ⟨i,hi,mem⟩)
    exact disjoint_left.mp disF inStock bad
  · intro x xc
    have cz : x ≠ z := fun e => xc (e.symm ▸ mem_insert_self _ _)
    have nc : x ∉ C := fun yes => xc (mem_insert_of_mem yes)
    obtain ⟨i,ix⟩ := s.paid.outside x nc
    have inB : ∃ j, x ∈ B j := by
      by_cases hi : Home v O t i
      · have xK : x ∈ K := mem_sdiff.mpr
          ⟨mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,ix⟩,nc⟩
        obtain ⟨j,jh,hx⟩ := (rI.image x).mp (mem_union_left _ xK)
        exact ⟨j,by change x ∈ splice v O L right t j; rwa [splice_home jh]⟩
      have xJ := (outerStock_exact x).mpr ⟨i,hi,ix⟩
      obtain ⟨j,jo,hx⟩ := (lI.image x).mp (mem_union_left _ (mem_erase.mpr
        ⟨cz,mem_sdiff.mpr ⟨xJ,nc⟩⟩))
      exact ⟨j,by change x ∈ splice v O L right t j; rwa [splice_outer jo]⟩
    obtain ⟨j,jx⟩ := inB
    exact ⟨j,⟨fun e => by rw [e,p_empty] at jx; simp at jx,
      fun e => by rw [e,m_empty] at jx; simp at jx⟩,jx⟩

end TwoLow
#print axioms TwoLow.g_bank
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G}
  {p t m k : I} {rank : I → ℕ} {h u g y c e z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem g_sponsor_centres (pose : Pose v O p t m {y,g} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (yt : y ∈ O t) (hm : Home v O t m)
    (hk : Home v O t k) (bid : value v k (O k) < value v k {c,u})
    (bare : A p = {z}) (zC : z ∉ C) (priv : ∀ j, j ≠ p → v j z ≤ value v j (O j)) :
    ∀ f ∈ insert e ((O t).erase y),
      value v p {h,f} < v p z ∧ value v m {h,f} < v m z := by
  classical
  obtain ⟨B,R,bank,_,_⟩ := s.g_bank pose pe ne yt hm hk bid bare zC priv
  let W := insert e ((O t).erase y)
  have ep : e ∈ O p := by rw [pe];simp
  have eC := (s.paid.active p (by simp)).2 ep
  have hC := s.highest.label
  have WC : W ⊆ C :=
    insert_subset eC ((erase_subset _ _).trans (s.paid.active t (by simp)).2)
  have eh : e ≠ h := fun e => (distinct s.paid).2.1 (s.paid.unique _ _ _ ep (e.symm ▸ s.at_m))
  have hW : h ∉ W := by
    intro inside
    rcases mem_insert.mp inside with eq|yes
    · exact eh eq.symm
    exact (distinct s.paid).2.2 (s.paid.unique _ _ _ (mem_of_mem_erase yes) s.at_m)
  have es : e ∉ (O t).erase y := fun eq =>
    (distinct s.paid).1 (s.paid.unique _ _ _ ep (mem_of_mem_erase eq))
  have size : W.card = 3 := by
    change (insert e ((O t).erase y)).card = 3
    rw [card_insert_of_notMem es,card_erase_of_mem yt,s.triple]
  have ph : v p h ≤ v p z := by
    simpa only [bare,value,sum_singleton] using (s.paid.paid p h hC).trans (pose.rise p)
  have centre (f : G) (fw : f ∈ W) :
      (v m z ≤ value v m {h,f} → False) ∧
      (v m h ≤ v m z → v p z ≤ value v p {h,f} → False) := by
    have fa : f ∈ C := WC fw
    have rest : (W.erase f).card = 2 := by rw [card_erase_of_mem fw,size]
    obtain ⟨b,hb⟩ := card_pos.mp (by rw [rest]; decide : 0 < (W.erase f).card)
    have bw := mem_of_mem_erase hb
    have ba := WC bw
    have bNf := (mem_erase.mp hb).1
    have hf : h ≠ f := fun eq => hW (eq.symm ▸ fw)
    have zb : z ≠ b := fun eq => zC (eq.symm ▸ ba)
    have zh : z ≠ h := fun eq => zC (eq.symm ▸ hC)
    have zf : z ≠ f := fun eq => zC (eq.symm ▸ fa)
    have bh : b ≠ h := fun eq => hW (eq ▸ bw)
    have C1 : ({h,f} : Finset G).card = 2 ∧ {h,f} ⊆ insert z C :=
      ⟨card_pair hf,by simp [insert_subset,hC,fa]⟩
    have C2 : ({z,b} : Finset G).card = 2 ∧ {z,b} ⊆ insert z C :=
      ⟨card_pair zb,by simp [insert_subset,ba]⟩
    have F1 : ({h,f} : Finset G) ⊆ insert z (insert h W) := by simp [insert_subset,fw]
    have F2 : ({z,b} : Finset G) ⊆ insert z (insert h W) := by simp [insert_subset,bw]
    have dis : Disjoint ({h,f} : Finset G) {z,b} := by
      apply disjoint_left.mpr
      intro q q1 q2
      simp only [mem_insert,mem_singleton] at q1 q2
      rcases q1 with rfl|rfl <;> rcases q2 with e|e
      · exact zh e.symm
      · exact bh e.symm
      · exact zf e.symm
      exact bNf e.symm
    have billH (i : I) (pay : v i z ≤ value v i {h,f}) :
        ∀ x ∈ insert z C, v i x ≤ value v i {h,f} := by
      intro x hx
      rcases mem_insert.mp hx with rfl|core
      · exact pay
      exact (s.highest.best i x core).trans (atom_le s.trial.nn _ (by simp))
    have billZ (i : I) (pay : v i h ≤ v i z) :
        ∀ x ∈ insert z C, v i x ≤ value v i {z,b} := by
      intro x hx
      have hold : v i z ≤ value v i ({z,b} : Finset G) := atom_le s.trial.nn _ (by simp)
      rcases mem_insert.mp hx with rfl|core
      · exact hold
      exact ((s.highest.best i x core).trans pay).trans hold
    constructor
    · intro pay
      obtain ⟨A',four⟩ := bank.mount C2 C1 F2 F1 dis.symm (billZ p ph) (billH m pay)
      exact s.trial.no4 ⟨_,_,A',four⟩
    intro mh pay
    obtain ⟨A',four⟩ := bank.mount C1 C2 F1 F2 dis (billH p pay) (billZ m mh)
    exact s.trial.no4 ⟨_,_,A',four⟩
  have mh : v m h ≤ v m z := by
    have eW : e ∈ W := mem_insert_self _ _
    exact (atom_le s.trial.nn m (by simp : h ∈ ({h,e} : Finset G))).trans
      ((lt_of_not_ge ((centre e eW).1)).le)
  intro f fw
  exact ⟨lt_of_not_ge ((centre f fw).2 mh),lt_of_not_ge ((centre f fw).1)⟩

end TwoLow
#print axioms TwoLow.g_sponsor_centres
end EFXNPlusFive.CommonTopMenu
