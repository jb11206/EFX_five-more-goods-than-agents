import EFXNPlusFive.SupportDispatch
import EFXNPlusFive.PacketObstruction

/-!
# Physical vacancy menus imply the two support terminals

The missing triple retains an explicitly funded *pair*.  In the other
branch the two reached pairs are obtained by counting active labels,
without assuming the two missing labels are themselves both active.
Only one reached pair is released. Every exterior row, including rows
in Z minus D, receives the actual receipt supplied by the closed side.
-/
namespace EFXNPlusFive.Support

open Finset Matching TwoTops

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {f : I → G} {h g : G} {D Z : Finset I}
  {s : I} {B : I → Finset G} {X Y : Finset G}

/-- The extra witness is precisely the one retained by the original
vacancy selector, not just a buyer for the whole triple. -/
structure Side (v : I → G → ℝ) (C : Finset G) (f : I → G) (D Z : Finset I)
    (s : I) (B : I → Finset G) : Prop where
  menu : VacantMenu v C s B
  pair : (B s).card = 3 → ∃ i Q, Q ⊆ B s ∧ Q.card = 2 ∧
    ∀ x ∈ C, v i x ≤ value v i Q
  closed : VacantMenu.ClosedSide v C s B Z
  inside : D ⊆ Z
  hole : s ∈ D

/-- The two terminal inventories, both rooted at actual exterior pairs. -/
def Bank (v : I → G → ℝ) (C : Finset G) (f : I → G) (h g : G) (D : Finset I)
    (X Y : Finset G) : Prop :=
  (∃ T ⊆ C \ {h,g}, T.card = 3 ∧ Cheap v f D T ∧ X ⊆ T ∧ Disjoint Y T) ∨
  (∃ R Q, Remount v C f D R Q ∧ R ⊆ C \ {h,g} ∧ R.card = 4 ∧ X ⊆ R ∧ Disjoint Y R)

namespace Cut

variable (c : Cut v C f h g D) (u : Side v C f D Z s B)
include c u

/-- Every active atom not in the occupied closed slots and not in the
missing packet belongs to an actual exterior pair. -/
private theorem exterior_pair {W : Finset G}
    (hw : (Z.erase s).biUnion B ∩ C ⊆ W) (hs : B s ⊆ W) (hc : W.card < 9) :
    ∃ j ∉ Z, (B j).card = 2 ∧ B j ⊆ C ∧ ∃ x ∈ B j, x ∉ W := by
  obtain ⟨A,B₀,paid⟩ := c.start
  have hn : ¬ C ⊆ W := fun hu => (not_lt_of_ge (card_le_card hu))
    (by rwa [paid.card_active c.excess])
  obtain ⟨x,hx,hxw⟩ := not_subset.mp hn
  obtain ⟨j,hj⟩ := u.menu.cover x
  have js : j ≠ s := fun e => hxw (hs (e ▸ hj))
  have jz : j ∉ Z := fun hz => hxw (hw (mem_inter.mpr
    ⟨mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨js,hz⟩,hj⟩, hx⟩))
  rcases u.menu.ordinary j js with h|⟨y,hy,he⟩
  · exact ⟨j,jz,h.1,h.2,x,hj,hxw⟩
  rw [he,mem_singleton] at hj
  exact (hy (hj ▸ hx)).elim

/-- Extract the actual X,Y and the corresponding terminal bank from one
closed vacancy side. The two-count on the interior is derived from the
physical packet inventory, not supplied by the caller. -/
theorem menu_bank (b : Bounds (PaidFour.eligible v C) f univ) :
    ∃ X Y, Outside v f D (C \ {h,g}) X Y ∧ Bank v C f h g D X Y := by
  let S := (D.erase s).biUnion B ∩ C
  obtain ⟨hs,hsc,hpure,htop⟩ := u.closed.stock u.menu c.nn b u.inside u.hole
    (c.block.shape b).1 (fun i => (c.chosen i).1) (fun i => (c.chosen i).2)
  change (Z.erase s).biUnion B ∩ C = S at hs
  change S.card = 4 at hsc
  rw [c.localTops] at htop
  change ({h,g} : Finset G) ⊆ S at htop
  have hlow (j : I) (hj : j ∉ Z.erase s) (hc : B j ⊆ C) :
      B j ⊆ C \ {h,g} := by
    intro x hx
    refine mem_sdiff.mpr ⟨hc hx,fun hxt => ?_⟩
    have hm : x ∈ (Z.erase s).biUnion B ∩ C := by rw [hs]; exact htop hxt
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp (mem_inter.mp hm).1
    exact hj (u.menu.unique i j x hxi hx ▸ hi)
  have notIn (j : I) (hj : j ∉ Z) : j ∉ Z.erase s :=
    fun hi => hj (mem_of_mem_erase hi)
  have hext (j : I) (hj : j ∉ Z) : Funded v f Dᶜ (B j) :=
    ⟨j,mem_compl.mpr (fun h' => hj (u.inside h')),
      u.menu.paid j (fun e => hj (e.symm ▸ u.closed.hole)) _ (c.chosen j).1⟩
  have hdis (j : I) (hj : j ∉ Z) : Disjoint (B j) S := by
    apply disjoint_left.mpr
    intro x hx hxs
    rw [← hs] at hxs
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp (mem_inter.mp hxs).1
    exact notIn j hj (u.menu.unique i j x hxi hx ▸ hi)
  have hsize : (B s).card ≤ 3 := by
    rcases u.menu.missing with ⟨hc,_⟩|hc <;> omega
  have hw : (S ∪ B s).card < 9 := by
    have hu := card_union_le S (B s)
    omega
  obtain ⟨j,hj,jc,jsub,_⟩ := c.exterior_pair u
    (by rw [hs]; exact subset_union_left) subset_union_right hw
  have jlow := hlow j (notIn j hj) jsub
  rcases u.menu.missing with ⟨tc,ts⟩|sc
  · have cheap : Cheap v f D (B s) := by
      intro P hp _ pf
      obtain ⟨i,hi,hwit⟩ := pf
      exact notMem_erase s Z (u.closed.reject i (u.inside hi) s
        (fun x hx => ((c.chosen i).2 x hx).trans
          (hwit.trans (value_mono_of_nonnegative v c.nn i hp))))
    obtain ⟨i,X,hx,xc,xf⟩ := u.pair tc
    have hpay := xf (f i) (c.chosen i).1
    have hi : i ∉ D := fun hid => cheap X hx xc ⟨i,hid,hpay⟩
    have jt : Disjoint (B j) (B s) := by
      apply disjoint_left.mpr
      intro z hz hzs
      exact hj ((u.menu.unique j s z hz hzs).symm ▸ u.closed.hole)
    have tlow := hlow s (notMem_erase s Z) ts
    exact ⟨X, B j, ⟨hx.trans tlow, jlow, xc, jc, Disjoint.mono_left hx jt.symm,
      ⟨i,mem_compl.mpr hi,hpay⟩, hext j hj⟩, Or.inl ⟨B s,tlow,tc,cheap,hx,jt⟩⟩
  have hc : ((S ∪ B s) ∪ B j).card < 9 := by
    have h1 := card_union_le S (B s)
    have h2 := card_union_le (S ∪ B s) (B j)
    omega
  obtain ⟨e,he,ec,es,x,hxe,hx⟩ := c.exterior_pair u
    (by rw [hs]; exact subset_union_left.trans subset_union_left)
    (subset_union_right.trans subset_union_left) hc
  have ej : e ≠ j := fun heq => hx (mem_union_right _ (heq ▸ hxe))
  have apart : Disjoint (B e) (B j) :=
    disjoint_left.mpr fun z hz hz' => ej (u.menu.unique e j z hz hz')
  have elow := hlow e (notIn e he) es
  let R := S \ {h,g} ∪ B e
  have rsub : R ⊆ C \ {h,g} := union_subset
    (sdiff_subset_sdiff (show S ⊆ C from inter_subset_right) (Subset.refl _)) elow
  have rc : R.card = 4 := by
    unfold R
    rw [card_union_of_disjoint (Disjoint.mono_left sdiff_subset (hdis e he).symm),
      card_sdiff_of_subset htop, hsc, card_pair c.ne, ec]
  have jr : Disjoint (B j) R := by
    apply disjoint_left.mpr
    intro z hz hzr
    rcases mem_union.mp hzr with h|h
    · exact disjoint_left.mp (hdis j hj) hz (mem_sdiff.mp h).1
    exact disjoint_left.mp apart h hz
  have heq : (D.erase s).biUnion B ∪ B e =
      D.biUnion (withTop (PaidFour.eligible v C) f) ∪ R := by
    rw [c.image, ← hpure]
    have base : (D.erase s).biUnion B =
        ((D.erase s).biUnion B \ C) ∪ S := by
      ext z
      simp only [S,mem_union,mem_sdiff,mem_inter]
      tauto
    have tS : ({h,g} : Finset G) ∪ (S \ {h,g}) = S := union_sdiff_of_subset htop
    unfold R
    rw [union_assoc, ← union_assoc ({h,g} : Finset G), tS,
      ← union_assoc, ← base]
  obtain ⟨Q,qstock,quniq,qpay,qheads⟩ := u.closed.exterior u.menu c.nn
    (fun i => (c.chosen i).1) (fun i => (c.chosen i).2)
    u.inside u.hole (notIn e he) heq
  exact ⟨B e,B j,⟨elow,jlow,ec,jc,apart,hext e he,hext j hj⟩,
    Or.inr ⟨R,Q,⟨qstock,quniq,qpay,qheads⟩,rsub,rc,subset_union_right,jr⟩⟩

end Cut

/-- From a paid four-pair entrance at the original prices, the only
remaining hypothesis is the homogeneous-top bound. The two distinct
vacancies are selected here, not given as extra hypotheses. -/
theorem paid_four_of_homogeneous_bound {A : Finset I} (paid : PaidFour v C A B)
    (nn : ∀ i x, 0 ≤ v i x) (hex : Fintype.card G = Fintype.card I + 5)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ x ∈ C, v i x ≤ v i (f i))
    (hom : ∀ Y ⊆ (univ : Finset I), (Y.image f).card ≤ 1 →
      Y.card ≤ (Y.biUnion (PaidFour.eligible v C)).card + 1) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  classical
  by_contra no
  have b := paid.bounds nn hex no hf hom
  obtain ⟨htwo,_,_⟩ := paid.two_top_obstruction nn hex no hf ht hom
  obtain ⟨h,g,hg,htops⟩ := card_eq_two.mp htwo
  have bank (i : I) : ∃ D X Y, i ∈ D ∧ Cut v C f h g D ∧
      Outside v f D (C \ {h,g}) X Y ∧ Bank v C f h g D X Y := by
    obtain ⟨Z,D,W,menu,pair,closed,hDZ,hi,blk⟩ := paid.menu_block nn hex no b hf ht i
    have localTops : D.image f = {h,g} := by
      rw [← htops]
      exact eq_of_subset_of_card_le (image_mono f (subset_univ D))
        (by rw [htwo,(blk.shape b).2.1])
    have c : Cut v C f h g D := ⟨nn,hex,⟨A,B,paid⟩,fun j => ⟨hf j,ht j⟩,htops,hg,localTops,blk⟩
    have u : Side v C f D Z i W := ⟨menu,pair,closed,hDZ,hi⟩
    obtain ⟨X,Y,w,q⟩ := c.menu_bank u b
    exact ⟨D,X,Y,hi,c,w,q⟩
  obtain ⟨s,_⟩ := card_pos.mp (show 0 < A.card by rw [paid.four]; decide)
  obtain ⟨D,X,Y,_,c,w,q⟩ := bank s
  obtain ⟨s',_,hs'⟩ := (ssubset_iff_of_subset c.block.proper.1).mp c.block.proper
  obtain ⟨D',X',Y',hsD',c',w',_⟩ := bank s'
  have hne : D ≠ D' := fun he => hs' (he.symm ▸ hsD')
  rcases q with ⟨T,htU,tc,cheap,hx,hy⟩|⟨R,Q,q,hr,rc,hx,hy⟩
  · exact no (c.triple_exit w htU tc cheap hx hy c'.block hne w')
  exact no (c.bare_exit w q hr rc hx hy c'.block hne w')

#print axioms Cut.menu_bank
#print axioms paid_four_of_homogeneous_bound
end EFXNPlusFive.Support

