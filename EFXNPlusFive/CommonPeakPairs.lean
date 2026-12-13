import EFXNPlusFive.CommonPeak

/-! The low cut bars two disjoint expensive pairs; crossing pairs
can be recombined without confusing any physical labels. -/
namespace EFXNPlusFive
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q M S T : Finset G} {O : I → Finset G}
  {h u g x z : G} {p t m k : I} {rank : I → ℕ}

namespace CommonReach
omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem crossing (nn : ∀ i z, 0 ≤ v i z) (parts : Parts C P Q M) (lo : value v k P < v k h)
    (cheap : ∀ K ⊆ Q, K.card = 2 → value v k K < v k h)
    (sc : S.card = 2) (sub : S ⊆ C) (away : Disjoint S M)
    (high : v k h ≤ value v k S) :
    ∃ x ∈ S, x ∈ Q ∧ S ⊆ insert x P := by
  have which (z : G) (hz : z ∈ S) : z ∈ P ∨ z ∈ Q :=
    ((parts.cover z).mp (sub hz)).imp_right
      (fun h' => h'.resolve_right (disjoint_left.mp away hz))
  have np : ¬ S ⊆ P := fun h' => not_lt_of_ge (high.trans (mono_value nn k h')) lo
  have nq : ¬ S ⊆ Q := fun h' => not_lt_of_ge high (cheap _ h' sc)
  obtain ⟨x,hx,xp⟩ := not_subset.mp np
  obtain ⟨y,hy,yq⟩ := not_subset.mp nq
  have yp := (which y hy).resolve_right yq
  have xy : x ≠ y := fun e => xp (e.symm ▸ yp)
  have eq : S = {x,y} := (eq_of_subset_of_card_le
    (insert_subset hx (singleton_subset_iff.mpr hy)) (by rw [card_pair xy,sc])).symm
  refine ⟨x,hx,(which x hx).resolve_left xp,?_⟩
  rw [eq]; exact insert_subset_insert x (singleton_subset_iff.mpr yp)

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem no_two_pairs (nn : ∀ i z, 0 ≤ v i z) (parts : Parts C P Q M) (lo : value v k P < v k h)
    (cheap : ∀ K ⊆ Q, K.card = 2 → value v k K < v k h)
    (sc : S.card = 2) (sub : S ⊆ C) (away : Disjoint S M)
    (tc : T.card = 2) (ts : T ⊆ C) (off : Disjoint T M)
    (dis : Disjoint S T) (sh : v k h ≤ value v k S) (th : v k h ≤ value v k T) : False := by
  obtain ⟨x,xs,xq,sp⟩ := crossing nn parts lo cheap sc sub away sh
  obtain ⟨y,yt,yq,tp⟩ := crossing nn parts lo cheap tc ts off th
  have xy : x ≠ y := fun e => disjoint_left.mp dis xs (e.symm ▸ yt)
  have qsub : ({x,y} : Finset G) ⊆ Q := insert_subset xq (singleton_subset_iff.mpr yq)
  have ap : Disjoint P ({x,y} : Finset G) :=
    (show Disjoint P Q from disjoint_left.mpr parts.pt).mono_right qsub
  have joined : S ∪ T ⊆ P ∪ ({x,y} : Finset G) := by
    apply union_subset
    · exact sp.trans (insert_subset (by simp) subset_union_left)
    exact tp.trans (insert_subset (by simp) subset_union_left)
  have pay := mono_value nn k joined
  simp only [value,sum_union dis,sum_union ap] at pay
  exact not_lt_of_ge ((add_le_add sh th).trans pay) (add_lt_add lo (cheap _ qsub (card_pair xy)))

end CommonReach

namespace CommonTopMenu.TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem reverse_setup (inside : Home v O p m) : Setup v C rank O t p m h := by
  refine ⟨?_,s.highest,inside,by rw [s.topPair,card_pair s.hu]⟩
  rw [show ({t,p,m} : Finset I) = {p,t,m} by ext; simp [or_left_comm]]
  exact s.trial

theorem base_parts : Parts C (O t) (insert g (O p)) (O m) := by
  have r : Parts (insert g (O m)) {g} ∅ (O m) := by
    refine ⟨fun y => by simp,fun y _ => notMem_empty _,?_,fun y hy => (notMem_empty y hy).elim⟩
    intro y hy
    rw [mem_singleton.mp hy]
    exact s.spare.free m
  apply Parts.swap
  simpa using parts_of_old s.paid s.spare r

theorem reverse_peak (inside : Home v O p m) :
    ∃ P Q, Parts C P Q (O m) ∧ 2 ≤ P.card ∧
      ∀ k, Home v O p k → value v k P < v k h ∧
        ∀ K ⊆ Q, K.card = 2 → value v k K < v k h := by
  have a := s.reverse_setup inside
  apply a.peak
  have old : Pose v O t p m (O t) (O m) O (Equiv.refl I) := by
    refine ⟨?_,fun _ _ => rfl,fun _ _ => rfl,fun _ => Or.inl rfl,settled_start s.trial.clear p⟩
    funext i
    change O i = board O t p m (O t) (O p) (O m) i
    unfold board
    split_ifs with e e' e'' <;> simp_all only
  have gain := mono_value s.trial.nn p (subset_insert g (O p))
  exact ⟨_,_,_,_,old,s.base_parts,(s.paid.active t (by simp)).1,
    fun i => s.paid.efx i t,⟨p,(a.cap p).trans gain,fun z hz =>
      (s.paid.efx p t z hz).trans gain⟩,.inl (fun i => s.paid.efx i t)⟩

theorem not_two_high (inside : Home v O p m) (path : Home v O p k)
    (sc : S.card = 2) (sub : S ⊆ C) (away : Disjoint S (O m))
    (tc : T.card = 2) (ts : T ⊆ C) (off : Disjoint T (O m))
    (dis : Disjoint S T) (sh : v k h ≤ value v k S) (th : v k h ≤ value v k T) : False := by
  obtain ⟨_,_,parts,_,low⟩ := s.reverse_peak inside
  obtain ⟨lo,cheap⟩ := low k path
  exact no_two_pairs s.trial.nn parts lo cheap sc sub away tc ts off dis sh th

end CommonTopMenu.TwoLow
#print axioms CommonTopMenu.TwoLow.not_two_high
end EFXNPlusFive
