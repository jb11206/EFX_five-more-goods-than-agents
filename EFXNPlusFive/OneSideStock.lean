import EFXNPlusFive.OneSideRoot

/-!
# A moving vacancy with two markers

The two markers are h and any one exterior top k distinct from h.
They have distinct paired packets. Every pair inside the low triple
is rejected at the active floor everywhere. The loose body at r may
be a pure label; one additional physical low label z stays loose.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour Early

variable {I G : Type*} {v : I → G → ℝ} {A : Finset I} {h k z : G}
    {f : I → G} {rank : I → ℕ} {B P : I → Finset G} {r p q t : I}
    {C X Y : Finset G}

def Bare (C X : Finset G) : Prop := ∃ x ∉ C, X = {x}

def Marked (C : Finset G) (h k : G) (X : Finset G) : Prop :=
  X ⊆ C ∧ X.card = 2 ∧ ((h ∈ X ∧ k ∉ X) ∨ (k ∈ X ∧ h ∉ X))

def Cheap (v : I → G → ℝ) (C X : Finset G) : Prop :=
  ∀ i, ∀ Y ⊆ X, ¬ FundedPair v C i Y

def Low (v : I → G → ℝ) (C : Finset G) (h k : G) (X : Finset G) : Prop :=
  X ⊆ C ∧ X.card = 3 ∧ h ∉ X ∧ k ∉ X ∧ Cheap v C X

def Body (v : I → G → ℝ) (C : Finset G) (h k : G) (X : Finset G) : Prop :=
  Bare C X ∨ Marked C h k X ∨ Low v C h k X

theorem Body.ne (u : Body v C h k X) : X.Nonempty := by
  rcases u with ⟨x,_,rfl⟩ | ⟨_,ht,_⟩ | ⟨_,ht,_⟩
  · exact singleton_nonempty _
  · exact card_pos.mp (by omega)
  · exact card_pos.mp (by omega)

theorem Body.marked (u : Body v C h k X) (hk : k ∈ C) (hx : k ∈ X) :
    X ⊆ C ∧ X.card = 2 ∧ h ∉ X := by
  rcases u with ⟨x,hxc,rfl⟩ | ⟨hs,ht,hm⟩ | ⟨_,_,_,hn,_⟩
  · exact (hxc (mem_singleton.mp hx ▸ hk)).elim
  · exact ⟨hs,ht,(hm.resolve_left (fun h' => h'.2 hx)).2⟩
  · exact (hn hx).elim

theorem Body.no_marks (u : Body v C h k X) (hh : h ∉ X) (hk : k ∉ X) :
    Bare C X ∨ X.card = 3 := by
  rcases u with hb | ⟨_,_,hm⟩ | ⟨_,hc,_⟩
  · exact Or.inl hb
  · exact (hm.elim (fun h' => hh h'.1) (fun h' => hk h'.1)).elim
  · exact Or.inr hc

theorem Cheap.mono (u : Cheap v C X) (hs : Y ⊆ X) : Cheap v C Y :=
  fun i _ hy => u i _ (hy.trans hs)

variable [DecidableEq G]

theorem Body.covers (u : Body v C h k X) (hv : ∀ i g, 0 ≤ v i g)
    {i : I} (hp : ∀ g ∈ C, v i g ≤ value v i Y) : Covers v i Y X := by
  rcases u with ⟨x,_,rfl⟩ | ⟨hsub,hc,_⟩ | ⟨hsub,hc,_,_,hcheap⟩
  · exact covers_of_bare hv i Y (card_singleton x)
  · exact covers_of_atoms hv hc.le (fun a ha => hp _ (hsub ha))
  · intro g hg
    by_contra! hgt
    have h2 : (X.erase g).card = 2 := by rw [card_erase_of_mem hg,hc]
    exact hcheap i _ (erase_subset g X)
      ⟨h2,(erase_subset g X).trans hsub,fun x hx => (hp x hx).trans hgt.le⟩

omit [DecidableEq G] in
theorem same_value {i : I} (g : SameOrBetter v i X Y) :
    value v i X ≤ value v i Y := by
  rcases g with rfl | h | h
  · exact le_rfl
  · exact h.le
  · exact h.1.le

variable [Fintype I] [Fintype G] [DecidableEq I]

/-- Hypotheses at the original cut, with one chosen exterior top.
No priority other than the original rank is introduced. -/
structure Setting (v : I → G → ℝ) (B : I → Finset G) (rank : I → ℕ)
    (A : Finset I) (f : I → G) (h k : G) (r : I) : Prop where
  old : Initial322 v rank B
  nn : ∀ i g, 0 ≤ v i g
  cut : Cut (eligible v (core B)) f A h
  tops : Tops v (core B) f
  no : ¬ Foundation v (core B)
  pivot : Pivot v B A r
  other : k ∈ univ.image f \ {h}

/-- P holds one body per physical row, including the loose body at r.
The temporary assignment is not required to pay its floor at r. -/
structure Stock (v : I → G → ℝ) (B : I → Finset G) (A : Finset I)
    (h k : G) (r : I) (P : I → Finset G) (z : G) : Prop where
  spare : z ∈ core B ∧ z ≠ h ∧ z ≠ k
  unused : ∀ i, z ∉ P i
  cover : ∀ g, g ≠ z → ∃ i, g ∈ P i
  unique : ∀ i j g, g ∈ P i → g ∈ P j → i = j
  body : ∀ i, Body v (core B) h k (P i)
  one : ∀ i j, (P i).card = 3 → (P j).card = 3 → i = j
  gain : ∀ i, i ≠ r → SameOrBetter v i (B i) (P i)
  fixed : ∀ i ∉ A, i ≠ r → P i = B i
  witness : ∃ i, value v i (B i) ≤ value v i (insert z (P r))

namespace Setting
variable (s : Setting v B rank A f h k r)
include s

theorem centre : h ∈ core B := s.cut.h_mem s.tops

theorem krow : ∃ b ∉ A, f b = k := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp s.other
  obtain ⟨b,_,he⟩ := mem_image.mp hm
  exact ⟨b,fun hb => hn (mem_singleton.mpr (he.symm.trans (s.cut.top b hb))),he⟩

theorem k_mem : k ∈ core B := by
  obtain ⟨b,_,rfl⟩ := s.krow
  exact s.tops.mem b

theorem kh : k ≠ h := fun he => (mem_sdiff.mp s.other).2 (mem_singleton.mpr he)

theorem needs_k {a : I} (ha : a ∈ A) (hx : FundedPair v (core B) a X)
    (hxh : h ∉ X) : k ∈ X :=
  s.cut.all_tops_in_pair s.nn s.old.eight s.tops s.old.three.eligible_union
    s.no ha hx hxh s.other

/-- A funded low pair on A kills all disjoint h-free pairs, at every
row, not merely at its old holder. -/
theorem cheap {a : I} (ha : a ∈ A) (hx : FundedPair v (core B) a X)
    (hxh : h ∉ X) (hyh : h ∉ Y) (hd : Disjoint X Y) : Cheap v (core B) Y := by
  intro i T hT hfund
  have hth : h ∉ T := fun hh => hyh (hT hh)
  by_cases hi : i ∈ A
  · exact disjoint_left.mp hd (s.needs_k ha hx hxh) (hT (s.needs_k hi hfund hth))
  · exact s.cut.cross_low s.nn s.old.eight s.tops s.old.three.eligible_union
      s.no ha hi hx hfund hxh hth (Disjoint.mono_right hT hd)

theorem owners :
    ∃ p q t, p ≠ q ∧ p ≠ t ∧ q ≠ t ∧ active B = {p,q,t} ∧
      (B p).card = 2 ∧ (B q).card = 2 ∧ (B t).card = 3 ∧ h ∈ B q := by
  obtain ⟨p,q,t,hpq,hpt,hqt,he,hp2,hq2,ht3⟩ := old_owners s.old
  have hm := s.cut.centre_in_old_pairs s.old s.nn s.tops s.no ⟨k,s.other⟩
    hpq hpt hqt he hp2 hq2
  rcases mem_union.mp hm with hm | hm
  · exact ⟨q,p,t,hpq.symm,hqt,hpt,by rw [he,insert_comm],hq2,hp2,ht3,hm⟩
  · exact ⟨p,q,t,hpq,hpt,hqt,he,hp2,hq2,ht3,hm⟩

/-- The h-free old pair on the inside is retained. If that pair is
outside, it is the pivot's loose body and may be exchanged with its spare. -/
theorem bridge {g : G} (hg : g ∈ free B)
    (hp : p ∈ active B) (hp2 : (B p).card = 2)
    (hph : h ∉ B p) (hgh : g ≠ h) :
    ∃ a ∈ A, ∃ X, FundedPair v (core B) a X ∧ h ∉ X ∧
      (p ∈ A → X = B p) ∧ ∃ z, z ∉ X ∧ insert z X = insert g (B p) := by
  by_cases ha : p ∈ A
  · exact ⟨p,ha,B p,⟨hp2,sub_core hp,s.old.three.paid p⟩,hph,
      fun _ => rfl,g,mem_free.mp hg p,rfl⟩
  obtain ⟨a,ha',X,hsub,hX,_⟩ := s.cut.exterior_pair s.old s.nn hp ha hp2 hg
  have hxh : h ∉ X := fun hh => (mem_insert.mp (hsub hh)).elim (Ne.symm hgh) hph
  have hc : (insert g (B p) \ X).card = 1 := by
    rw [card_sdiff_of_subset hsub,card_insert_of_notMem (mem_free.mp hg _),hp2,hX.two]
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  have hm : z ∈ insert g (B p) \ X := by rw [hz]; exact mem_singleton_self _
  have he := sdiff_union_of_subset hsub
  rw [hz,singleton_union] at he
  exact ⟨a,ha',X,hX,hxh,fun h => (ha h).elim,z,(mem_sdiff.mp hm).2,he⟩

theorem release_perm (hp : p ∈ active B) :
    ∃ σ : Equiv.Perm I, (∀ i, i ≠ r → σ i = i ∨ Buy v B i (σ i)) ∧
      (∀ i ∉ A, i ≠ r → σ i = i) ∧ (p ∉ A → σ r = p) := by
  by_cases hpa : p ∈ A
  · obtain ⟨σ,_,hloose,hfixed⟩ := s.pivot.release s.old s.nn
    exact ⟨σ,hloose,hfixed,fun hn => (hn hpa).elim⟩
  · have hpr := s.pivot.active_owner hp hpa
    exact ⟨Equiv.refl _,fun _ _ => Or.inl rfl,fun _ _ _ => rfl,fun _ => hpr.symm⟩

/-- The initial stock is obtained at the actual old prices. If the
exterior pivot holds a pure packet, release it via the path permutation
first; its former label is then already inside. -/
theorem stock : ∃ P z, Stock v B A h k r P z := by
  classical
  obtain ⟨p,q,t,hpq,hpt,hqt,he,hp2,hq2,ht3,hhq⟩ := s.owners
  have hp : p ∈ active B := by rw [he]; exact mem_insert_self _ _
  have hq : q ∈ active B := by rw [he]; exact mem_insert_of_mem (mem_insert_self _ _)
  have ht : t ∈ active B := by rw [he]; simp
  have hph : h ∉ B p := fun hx => hpq (s.old.unique p q h hx hhq)
  have hth : h ∉ B t := fun hx => hqt (s.old.unique q t h hhq hx)
  obtain ⟨g,hgC,hfree,hcov⟩ := s.old.spare
  have hgh : g ≠ h := fun e => hfree q (e.symm ▸ hhq)
  obtain ⟨a,ha,X,hX,hxh,hrigid,z,hzx,hZ⟩ := s.bridge (mem_free.mpr hfree) hp hp2 hph hgh
  have hkx := s.needs_k ha hX hxh
  have hdis (j) (hjp : j ≠ p) : Disjoint (insert z X) (B j) := by
    rw [hZ]
    apply disjoint_left.mpr
    intro x hx hj
    rcases mem_insert.mp hx with rfl | hx
    · exact hfree j hj
    · exact hjp (s.old.unique j p _ hj hx)
  have hqk : k ∉ B q := disjoint_left.mp (hdis q hpq.symm) (mem_insert_of_mem hkx)
  have htk : k ∉ B t := disjoint_left.mp (hdis t hpt.symm) (mem_insert_of_mem hkx)
  have hcheap : Cheap v (core B) (B t) :=
    s.cheap ha hX hxh hth (Disjoint.mono_left (subset_insert z X) (hdis t hpt.symm))
  have hzc : z ∈ core B := by
    have hm : z ∈ insert g (B p) := by rw [← hZ]; exact mem_insert_self _ _
    exact insert_subset hgC (sub_core hp) hm
  have hzh : z ≠ h := fun e =>
    disjoint_left.mp (hdis q hpq.symm) (mem_insert_self _ _) (e.symm ▸ hhq)
  have hzk : z ≠ k := fun e => hzx (e.symm ▸ hkx)
  let D (i) := if i = p then X else B i
  have don : D p = X := ite_eq_left rfl
  have doff (j) (hj : j ≠ p) : D j = B j := ite_eq_right hj
  have dne (j) : z ∉ D j := by
    by_cases hj : j = p
    · rw [hj,don]; exact hzx
    · rw [doff j hj]; exact disjoint_left.mp (hdis j hj) (mem_insert_self _ _)
  have dcov (x) (hx : x ≠ z) : ∃ j, x ∈ D j := by
    by_cases hm : x ∈ insert g (B p)
    · rw [← hZ] at hm
      exact ⟨p,by rw [don]; exact (mem_insert.mp hm).resolve_left hx⟩
    · obtain ⟨j,hj⟩ := hcov x (fun e => hm (mem_insert.mpr (Or.inl e)))
      have hjp : j ≠ p := fun e => hm (mem_insert_of_mem (e ▸ hj))
      exact ⟨j,by rw [doff j hjp]; exact hj⟩
  have duni (j l x) (hj : x ∈ D j) (hl : x ∈ D l) : j = l := by
    by_cases hjp : j = p <;> by_cases hlp : l = p
    · exact hjp.trans hlp.symm
    · rw [hjp,don] at hj
      rw [doff l hlp] at hl
      exact (disjoint_left.mp (hdis l hlp) (mem_insert_of_mem hj) hl).elim
    · rw [hlp,don] at hl
      rw [doff j hjp] at hj
      exact (disjoint_left.mp (hdis j hjp) (mem_insert_of_mem hl) hj).elim
    · rw [doff j hjp] at hj
      rw [doff l hlp] at hl
      exact s.old.unique _ _ _ hj hl
  have dbod (j) : Body v (core B) h k (D j) := by
    by_cases hja : j ∈ active B
    · rw [he,mem_insert,mem_insert,mem_singleton] at hja
      rcases hja with h | h | h
      · rw [h,don]
        exact Or.inr (Or.inl ⟨hX.inside,hX.two,Or.inr ⟨hkx,hxh⟩⟩)
      · rw [h,doff q hpq.symm]
        exact Or.inr (Or.inl ⟨sub_core hq,hq2,Or.inl ⟨hhq,hqk⟩⟩)
      · rw [h,doff t hpt.symm]
        exact Or.inr (Or.inr ⟨sub_core ht,ht3,hth,htk,hcheap⟩)
    · rw [doff j (fun e => hja (e.symm ▸ hp))]
      exact Or.inl (s.old.three.bare j hja)
  have dthree (j) (hj : (D j).card = 3) : j = t := by
    by_cases hjp : j = p
    · rw [hjp,don,hX.two] at hj; contradiction
    rw [doff j hjp] at hj
    have ha' : j ∈ active B := mem_active.mpr (by omega)
    rw [he,mem_insert,mem_insert,mem_singleton] at ha'
    rcases ha' with he' | he' | he'
    · exact (hjp he').elim
    · rw [he',hq2] at hj; contradiction
    · exact he'
  obtain ⟨σ,hmove,hfix,hif⟩ := s.release_perm hp
  have dkeep (j) (hj : j ≠ r) : D (σ j) = B (σ j) := by
    by_cases he' : σ j = p
    · by_cases hpa : p ∈ A
      · rw [he',don,hrigid hpa]
      · exact (hj (σ.injective (he'.trans (hif hpa).symm))).elim
    · exact doff _ he'
  refine ⟨fun j => D (σ j),z,⟨hzc,hzh,hzk⟩,fun j => dne _,?_,
    fun j l x hj hl => σ.injective (duni _ _ x hj hl),fun j => dbod _,
    fun j l hj hl => σ.injective ((dthree _ hj).trans (dthree _ hl).symm),?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := dcov x hx
    exact ⟨σ.symm j,by simpa using hj⟩
  · intro j hj
    rw [dkeep j hj]
    rcases hmove j hj with he' | hgt
    · exact Or.inl (by rw [he'])
    · exact Or.inr (Or.inl hgt)
  · intro j hja hj
    rw [dkeep j hj,hfix j hja hj]
  · refine ⟨σ r,value_mono_of_nonnegative v s.nn _ ?_⟩
    by_cases hrp : σ r = p
    · rw [hrp,don,hZ]
      exact subset_insert _ _
    · rw [doff _ hrp]
      exact subset_insert _ _

end Setting

namespace Stock
variable (u : Stock v B A h k r P z)
include u

theorem at_price (s : Setting v B rank A f h k r) {i : I} (hi : i ≠ r) :
    ∀ x ∈ core B, v i x ≤ value v i (P i) :=
  fun x hx => (s.old.three.paid i x hx).trans (same_value (u.gain i hi))

theorem k_slot (s : Setting v B rank A f h k r) :
    ∃ j, (j = r ∨ j ∈ A) ∧ k ∈ P j := by
  obtain ⟨j,hj⟩ := u.cover k u.spare.2.2.symm
  refine ⟨j,?_,hj⟩
  by_cases hjr : j = r
  · exact Or.inl hjr
  · right
    by_contra hja
    obtain ⟨x,hx,he⟩ := s.old.three.bare j (s.pivot.bare j hja hjr)
    rw [u.fixed j hja hjr,he,mem_singleton] at hj
    exact hx (hj ▸ s.k_mem)

/-- With a four-low pool the k-pair is physically seated in A and
therefore all six pairs within the pool are universally cheap. -/
theorem low_pool (s : Setting v B rank A f h k r)
    (hl : Low v (core B) h k (P r)) : Cheap v (core B) (insert z (P r)) := by
  obtain ⟨j,hja,hj⟩ := u.k_slot s
  have hjr : j ≠ r := fun he => hl.2.2.2.1 (he ▸ hj)
  obtain ⟨hsub,h2,hnh⟩ := (u.body j).marked s.k_mem hj
  refine s.cheap (hja.resolve_left hjr) ⟨h2,hsub,u.at_price s hjr⟩ hnh ?_ ?_
  · exact fun hm => (mem_insert.mp hm).elim u.spare.2.1.symm hl.2.2.1
  · apply disjoint_left.mpr
    intro x hx hm
    rcases mem_insert.mp hm with rfl | hr
    · exact u.unused j hx
    · exact hjr (u.unique _ _ _ hx hr)

end Stock
#print axioms Setting.stock
#print axioms Stock.low_pool
end EFXNPlusFive.OneSide
