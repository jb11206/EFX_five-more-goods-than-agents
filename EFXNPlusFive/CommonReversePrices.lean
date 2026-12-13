import EFXNPlusFive.CommonOutsideStart
import EFXNPlusFive.CommonReverseFrame

/-!
# Original prices for the reverse cut [1466]

Only the weak bound T ≤ h on the p cone is needed. A disputed alternate
triple in the t cone forces an original mixed g request on one of its
two retained T atoms. A disjoint two-slot comparison then guards both
opposite pairs throughout the t cone.
-/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk)

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {B : I → Finset G}
  {rank : I → ℕ} {h u g c e x a b w y : G} {p t m i j : I} {σ : Equiv.Perm I}

abbrev alt (T : Finset G) (x g : G) := insert g (T.erase x)

structure Reverse (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (B : I → Finset G) (p t m : I) (h u g c e : G) (σ : Equiv.Perm I)
    (w : G) : Prop extends Private v C rank B p t m h u g c e σ w where
  low : ∀ i, Walk (Arc v B) p i → value v i (B t) ≤ v i h

structure Dispute (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (B : I → Finset G) (p t m : I) (h u g c e : G) (σ : Equiv.Perm I)
    (w x : G) : Prop extends Reverse v C rank B p t m h u g c e σ w where
  arm : x ∈ B t
  strict : ∃ i, Walk (Arc v B) t i ∧ value v i (B i) < value v i (alt (B t) x g)

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem slide {P T H : Finset G}
    (s : Parts C P T (insert g H)) (ng : g ∉ H) : Parts C (insert g P) T H := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x; rw [s.cover]; simp only [mem_insert]; tauto
  · intro x hx ht
    rcases mem_insert.mp hx with eq|hp
    · exact s.th x ht (mem_insert.mpr (.inl eq))
    exact s.pt x hp ht
  · intro x hx hh
    rcases mem_insert.mp hx with eq|hp
    · exact ng (eq ▸ hh)
    exact s.ph x hp (mem_insert_of_mem hh)
  exact fun x ht hh => s.th x ht (mem_insert_of_mem hh)

namespace Reverse
variable (s : Reverse v C rank B p t m h u g c e σ w)
include s

theorem alternate_price (pi : Walk (Arc v B) p i) (x : G) :
    value v i (alt (B t) x g) ≤ value v i {h,g} := by
  have ng : g ∉ (B t).erase x := fun hg => s.spare.free t (mem_erase.mp hg).2
  have bound := (mono_value s.trial.nn i (erase_subset x (B t))).trans (s.low i pi)
  rw [pair_comm h g]
  simp only [alt,value,sum_insert ng,sum_insert (show g ∉ ({h} : Finset G) by
    simpa using s.hg.symm),sum_singleton]
  exact add_le_add_right bound _

theorem final_parts : Parts C {c,u} (insert g (B t)) {h,e} :=
  (slide (s.parts (z:=g) (y:=e) (.inr ⟨rfl,rfl⟩)).swap
    (by simp [s.hg.symm,(s.off_g s.other).symm])).swap

end Reverse

namespace Dispute
variable (s : Dispute v C rank B p t m h u g c e σ w x)
include s

theorem xt : x ∈ C := (s.paid.active t (by simp)).2 s.arm
theorem xg : x ≠ g := fun eq => s.spare.free t (eq ▸ s.arm)
theorem xp : x ∉ B p := fun hx =>
  (CommonTopMenu.distinct s.paid).1 (s.paid.unique p t x hx s.arm)
theorem size : (insert x (B p)).card = 3 := by rw [card_insert_of_notMem s.xp,s.pair]

theorem parts_D : Parts C (B m) (alt (B t) x g) (insert x (B p)) := by
  have trivial : Parts (insert g (B m)) ∅ ∅ (insert g (B m)) :=
    ⟨fun a => by simp,fun _ h => (notMem_empty _ h).elim,
      fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩
  have old := parts_of_old s.paid s.spare trivial
  simp only [union_empty] at old
  have mid := (slide old.swap (s.spare.free m)).reverse.swap
  have eq : insert g (B t) = insert x (alt (B t) x g) := by
    rw [alt,insert_comm x g,insert_erase s.arm]
  rw [eq] at mid
  exact (slide mid (by simp [alt,s.xg])).reverse.swap

theorem obstruction :
    ∃ y ∈ (B t).erase x, ∃ j, value v j (B j) < value v j {y,g} := by
  by_contra! paid
  have guard : Early.Guarded v B (alt (B t) x g) := fun i =>
    pad_heads s.trial.nn (by rw [card_erase_of_mem s.arm,s.triple])
      (s.paid.efx i t x s.arm) (fun y hy => paid y hy i)
  have ng : g ∉ (B t).erase x := fun hg => s.spare.free t (mem_erase.mp hg).2
  have sz : 2 ≤ (alt (B t) x g).card := by
    rw [alt,card_insert_of_notMem ng,card_erase_of_mem s.arm,s.triple]; decide
  obtain ⟨k,tk,bid⟩ := s.strict
  exact not_lt_of_ge (s.trial.no_local (by simp) s.spare.mem s.spare.free
    (insert_subset_insert g (erase_subset x (B t))) sz guard tk) bid

/-- Both opposite arms are paid in the t cone. The g+y buyer comes
from the p side, so the retained M may travel intact. -/
theorem both (ha : a ∈ B p) (ti : Walk (Arc v B) t i) :
    value v i {a,x} ≤ value v i (B i) := by
  apply le_of_not_gt
  intro bid
  obtain ⟨y,hy,j,jbid⟩ := s.obstruction
  obtain ⟨yx,yt⟩ := mem_erase.mp hy
  obtain ⟨pj,nt,_,_⟩ := s.pair_location yt jbid
  have yg : y ≠ g := fun eq => s.spare.free t (eq ▸ yt)
  have ag := s.off_g ha
  have ax : a ≠ x := fun eq => s.xp (eq ▸ ha)
  have ay : a ≠ y := fun eq =>
    (CommonTopMenu.distinct s.paid).1 (s.paid.unique p t y (eq ▸ ha) yt)
  have sc := insert_subset ((s.paid.active t (by simp)).2 yt) (singleton_subset_iff.mpr s.spare.mem)
  have tc := insert_subset (s.active ha) (singleton_subset_iff.mpr s.xt)
  apply s.trial.no_dual (by simp) (by simp) (CommonTopMenu.distinct s.paid).1 sc tc
    (card_pair yg).ge (card_pair ax).ge _ _ (pair_guard sc (card_pair yg) s.paid.paid)
    (pair_guard tc (card_pair ax) s.paid.paid) pj ti nt jbid bid.le
  · apply disjoint_left.mpr
    intro q hq
    rcases mem_insert.mp hq with eq|eq
    · rw [eq];simp [ay.symm,yx]
    rw [mem_singleton.mp eq];simp [ag.symm,s.xg.symm]
  intro q hq
  simp only [mem_union,mem_insert,mem_singleton] at hq
  rcases hq with (eq|eq)|(eq|eq)
  · exact .inr (.inl (eq.symm ▸ yt))
  · exact .inr (.inr (eq.symm ▸ s.spare.free))
  · exact .inl (eq.symm ▸ ha)
  exact .inr (.inl (eq.symm ▸ s.arm))

theorem old_D (pay : ∀ y ∈ B t, value v i {y,g} ≤ value v i (B i)) :
    Covers v h (alt (B t) x g) i (value v i (B i)) :=
  ⟨s.paid.paid i h s.highest.label,
    pad_heads s.trial.nn (by rw [card_erase_of_mem s.arm,s.triple])
    (s.paid.efx i t x s.arm) (fun y hy => pay y (mem_erase.mp hy).2)⟩

theorem at_p : Covers v h (alt (B t) x g) p (value v p (B p)) :=
  s.old_D (fun _ hy => s.root_g hy)

theorem at_m : Covers v h (alt (B t) x g) m (value v m (B m)) :=
  ⟨s.paid.paid m h s.highest.label,
    heads_of_ge s.trial.nn ((s.alternate_price s.reaches_m x).trans (s.shut_m m .refl))⟩

theorem at_t_side (ti : Walk (Arc v B) t i) :
    Covers v h (alt (B t) x g) i (value v i (B i)) :=
  s.old_D (fun _ hy => s.shut_x hy _ ti)

theorem at_exterior (nt : ¬ Walk (Arc v B) t i) :
    Covers v h (alt (B t) x g) i (value v i (hold B p c u σ i)) :=
  ⟨(s.paid.paid i h s.highest.label).trans (s.chosen.gain i),
    heads_of_ge s.trial.nn ((s.alternate_price (s.reaches_outside nt) x).trans
      (s.exterior_high nt))⟩

theorem at_private : Covers v h (alt (B t) x g) m (v m w) :=
  ⟨(atom_le s.trial.nn m (show h ∈ ({h,g} : Finset G) by simp)).trans s.aboveG.le,
    heads_of_ge s.trial.nn ((s.alternate_price s.reaches_m x).trans s.aboveG.le)⟩

end Dispute
#print axioms Dispute.parts_D
#print axioms Dispute.both
end EFXNPlusFive.CommonOutside
