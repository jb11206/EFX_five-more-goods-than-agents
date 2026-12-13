import EFXNPlusFive.CommonPriority
import EFXNPlusFive.CommonInnerPrivate

/-! A high alternate at p: the local side is precisely the rows
not reached by p or m. We need no closure claim for an unpriced
graph of labels. A disjoint request supplies its own side proof. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

def Only (v : I → G → ℝ) (O : I → Finset G) (p m i : I) : Prop :=
  ¬ Home v O p i ∧ ¬ Home v O m i

def Trade (v : I → G → ℝ) (O : I → Finset G) (p : I) (R P : Finset G) : Prop :=
  ∃ a ∈ O p, ∃ x ∈ R, P = {a,x} ∧ value v p P ≤ value v p (O p)

structure Large (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g : G) (R : Finset G) (e : G) : Prop
    extends TwoLow v C rank O p t m h u g where
  count : R.card = 3
  area : R ⊆ insert g (O t)
  contains : g ∈ R
  old_pairs : ∀ i x, x ∈ R → ∀ y ∈ R, value v i {x,y} ≤ value v i (O i)
  cheap : ∀ c ∈ O p, value v t {c,g} ≤ value v t (O t)
  order : rank m < rank p ∨ rank t < rank p
  arm : e ∈ O p
  large : value v p {h,e} < value v p R

namespace Large
variable (L : Large v C rank O p t m h u g R e)
include L

theorem pc (ha : a ∈ O p) : a ∈ C := (L.paid.active p (by simp)).2 ha
theorem rc (hx : x ∈ R) : x ∈ C :=
  (insert_subset L.toTwoLow.spare.mem (L.paid.active t (by simp)).2) (L.area hx)

theorem outside (hx : x ∈ R) : x ∉ O p ∧ x ∉ O m := by
  rcases mem_insert.mp (L.area hx) with rfl|xt
  · exact ⟨L.toTwoLow.spare.free _,L.toTwoLow.spare.free _⟩
  exact ⟨fun hp => (distinct L.paid).1 (L.paid.unique _ _ _ hp xt),
    fun hm => (distinct L.paid).2.2 (L.paid.unique _ _ _ xt hm)⟩

theorem ax (ha : a ∈ O p) (hx : x ∈ R) : a ≠ x :=
  fun h' => (L.outside hx).1 (h' ▸ ha)

theorem am (ha : a ∈ O p) : a ∉ O m :=
  fun e' => (distinct L.paid).2.1 (L.paid.unique _ _ _ ha e')

theorem ap (ha : a ∈ O p) (hx : x ∈ R) :
    ({a,x} : Finset G) ⊆ C :=
  insert_subset (L.pc ha) (singleton_subset_iff.mpr (L.rc hx))

theorem ends (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (hx : x ∈ R) (hy : y ∈ R) (xy : x ≠ y) :
    Patch C {a,x} {b,y} (O m) := by
  refine ⟨⟨(card_pair (L.ax ha hx)).ge,L.ap ha hx⟩,
    ⟨(card_pair (L.ax hb hy)).ge,L.ap hb hy⟩,L.paid.active m (by simp),?_,?_,?_⟩
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · simp [ab,L.ax ha hy]
    simp [xy,(L.ax hb hx).symm]
  · intro w hw
    rcases mem_insert.mp hw with rfl|e'
    · exact L.am ha
    rw [mem_singleton.mp e']; exact (L.outside hx).2
  intro w hw
  rcases mem_insert.mp hw with rfl|e'
  · exact L.am hb
  rw [mem_singleton.mp e']; exact (L.outside hy).2

theorem to_t (oi : Only v O p m i) : Home v O t i :=
  ((L.origins i).resolve_left oi.1).resolve_right oi.2

theorem next (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (hx : x ∈ R) (hy : y ∈ R) (xy : x ≠ y)
    (oi : Only v O p m i) (bid : value v i (O i) < value v i {a,x})
    (want : value v j (O j) < value v j {b,y}) : Only v O p m j := by
  have ax' := L.pair_guarded (L.pc ha) (L.rc hx)
  have by' := L.pair_guarded (L.pc hb) (L.rc hy)
  have patch := L.ends ha hb ab hx hy xy
  have noj : ¬ Home v O p j := by
    intro pj
    have locality (w) (hw : w ∈ ({a,x} : Finset G) ∪ {b,y}) :
        w ∈ O t ∨ w ∈ O p ∨ ∀ l, w ∉ O l := by
      have fromR (z) (hz : z ∈ R) : z ∈ O t ∨ z ∈ O p ∨ ∀ l, z ∉ O l := by
        rcases mem_insert.mp (L.area hz) with rfl|e'
        · exact .inr (.inr L.toTwoLow.spare.free)
        exact .inl e'
      simp only [mem_union,mem_insert,mem_singleton] at hw
      rcases hw with (rfl|rfl)|(rfl|rfl)
      · exact .inr (.inl ha)
      · exact fromR _ hx
      · exact .inr (.inl hb)
      exact fromR _ hy
    exact L.trial.no_dual (by simp) (by simp) (distinct L.paid).1.symm
      patch.left.2 patch.middle.2 patch.left.1 patch.middle.1 (disjoint_left.mpr patch.pt)
      locality ax' by' (L.to_t oi) pj oi.1 bid want.le
  refine ⟨noj,fun mj => ?_⟩
  have high : v p h ≤ value v p (O m) := by
    have h' := mono_value L.trial.nn p (singleton_subset_iff.mpr L.toTwoLow.at_m)
    simpa [value] using h'
  have order := L.priority (rotate_old (rotate_old L.paid)) patch
    (fun k => ⟨ax' k,by' k,L.paid.efx k m⟩) (L.to_t oi) mj oi.2 oi.1 noj bid want
    ⟨high,Heads.raise (L.at_high (L.pc ha) (L.rc hx) _) high,
      Heads.raise (L.at_high (L.pc hb) (L.rc hy) _) high,self_heads L.trial.nn _ _⟩
  exact L.order.elim order.2.1.not_gt order.1.not_gt

theorem initial :
    ∃ a ∈ O p, ∃ j, Only v O p m j ∧ t ≠ j ∧ value v j (O j) < value v j {a,g}
      ∧ Trade v O p R {a,g} := by
  obtain ⟨a,ha,j,_,out,off,bid,_⟩ := L.toTwoLow.layout.low_sources.2.2
  obtain ⟨b,ab,pp⟩ := split_pair L.pair ha
  have hb : b ∈ O p := by rw [pp];simp
  refine ⟨a,ha,j,⟨out,off⟩,fun e' => (L.cheap a ha).not_gt (e'.symm ▸ bid),
    bid,a,ha,g,L.contains,rfl,?_⟩
  rw [pp,pair_price _ _ (L.ax ha L.contains),pair_price _ _ ab]
  exact add_le_add le_rfl (L.spare_at_pair (by simp) L.pair hb)

end Large
#print axioms Large.next
#print axioms Large.initial
end
end EFXNPlusFive.CommonTopMenu
