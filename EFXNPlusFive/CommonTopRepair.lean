import EFXNPlusFive.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Physical return after installing an alternate triple [1844]

Use two genuinely open seats for the centres. A rack accounts for every
physical good except the *explicit* reserve, before a central award is made.
The triple D is already seated: none of its heads is a second ticket.
Nonnegative prices, with no genericity needed in this module.
-/
namespace EFXNPlusFive.CommonTopRepair
open Finset
noncomputable section

variable {I G : Type*} [DecidableEq G]
variable {v : I → G → ℝ} {L : I → ℝ} {D F : Finset G} {p m : I}
variable {B : I → Finset G}

def Heads (v : I → G → ℝ) (i : I) (S : Finset G) (w : ℝ) : Prop :=
  ∀ x ∈ S, value v i (S.erase x) ≤ w

def Pays (v : I → G → ℝ) (L : I → ℝ) (D : Finset G) (i : I) (w : ℝ) : Prop :=
  L i ≤ w ∧ Heads v i D w

theorem Pays.mono {i : I} {w w' : ℝ} (h : Pays v L D i w) (hw : w ≤ w') :
    Pays v L D i w' :=
  ⟨h.1.trans hw, fun x hx => (h.2 x hx).trans hw⟩

omit [DecidableEq G] in
theorem mono_value (nn : ∀ i g, 0 ≤ v i g) (i : I) {A C : Finset G} (sub : A ⊆ C) :
    value v i A ≤ value v i C :=
  sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nn i x)

omit [DecidableEq G] in
theorem atom_le (nn : ∀ i g, 0 ≤ v i g) (i : I) {x : G} {S : Finset G}
    (hx : x ∈ S) : v i x ≤ value v i S := by
  simpa only [value, sum_singleton] using mono_value nn i (singleton_subset_iff.mpr hx)

theorem bare_heads {i : I} {x : G} {w : ℝ} (hw : 0 ≤ w) :
    Heads v i {x} w := by
  intro z hz
  rw [mem_singleton.mp hz, erase_singleton]
  simpa [value] using hw

theorem pair_heads (nn : ∀ i g, 0 ≤ v i g) {i : I} {w : ℝ} {x y : G}
    (cx : v i x ≤ w) (cy : v i y ≤ w) : Heads v i {x, y} w := by
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact (mono_value nn i (erase_insert_subset z {y})).trans
      (by simpa [value] using cy)
  · rw [mem_singleton.mp hz]
    have sub : ({x, y} : Finset G).erase y ⊆ {x} := by
      intro a ha
      obtain ⟨ne, mem⟩ := mem_erase.mp ha
      exact mem_singleton.mpr ((mem_insert.mp mem).resolve_right
        (fun t => ne (mem_singleton.mp t)))
    exact (mono_value nn i sub).trans (by simpa [value] using cx)

def Regular (v : I → G → ℝ) (L : I → ℝ) (D T : Finset G) : Prop :=
  T = D ∨ (∃ x, T = {x}) ∨
  ∃ x y, T = {x, y} ∧ (∀ i, v i x ≤ L i) ∧ (∀ i, v i y ≤ L i)

omit [DecidableEq G] in
def Other (p m i : I) : Prop := i ≠ p ∧ i ≠ m

/-- At all rows except p,m the displayed packets are real receipts.
The values B p, B m are ignored and may be set to the empty set. -/
structure Rack (v : I → G → ℝ) (L : I → ℝ) (D : Finset G) (p m : I)
    (F : Finset G) (B : I → Finset G) : Prop where
  sep : p ≠ m
  cover : ∀ g, g ∉ F → ∃ r, Other p m r ∧ g ∈ B r
  free : ∀ r, Other p m r → ∀ g ∈ B r, g ∉ F
  uniq : ∀ r s, Other p m r → Other p m s → ∀ g ∈ B r, g ∈ B s → r = s
  shape : ∀ r, Other p m r → Regular v L D (B r)
  paid : ∀ r, Other p m r → Pays v L D r (value v r (B r))

theorem Rack.flip (R : Rack v L D p m F B) : Rack v L D m p F B := by
  refine ⟨R.sep.symm, ?_, fun r hr => R.free r hr.symm, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨r, hr, h⟩ := R.cover g hg
    exact ⟨r, hr.symm, h⟩
  · exact fun r s hr hs => R.uniq r s hr.symm hs.symm
  · exact fun r hr => R.shape r hr.symm
  · exact fun r hr => R.paid r hr.symm

/-- The two central awards partition the actual reserve. The head obligations
are only for these two packets; D, retained pairs and bare labels are checked
here directly. -/
theorem Rack.finish [Fintype G] (R : Rack v L D p m F B) (nn : ∀ i g, 0 ≤ v i g)
    (A C : Finset G) (part : ∀ x, x ∈ F ↔ x ∈ A ∨ x ∈ C)
    (sep : ∀ x ∈ A, x ∉ C)
    (pa : Pays v L D p (value v p A)) (mc : Pays v L D m (value v m C))
    (atP : Heads v p C (value v p A)) (atM : Heads v m A (value v m C))
    (out : ∀ i, Other p m i →
      Heads v i A (value v i (B i)) ∧ Heads v i C (value v i (B i))) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  classical
  let Q : I → Finset G := fun i => if i = p then A else if i = m then C else B i
  have qp : Q p = A := by simp [Q]
  have qm : Q m = C := by simp [Q, R.sep.symm]
  have qr (r) (hr : Other p m r) : Q r = B r := by simp [Q, hr.1, hr.2]
  have casesAt (r : I) (x : G) (hx : x ∈ Q r) :
      (r = p ∧ x ∈ A) ∨ (r = m ∧ x ∈ C) ∨ (Other p m r ∧ x ∈ B r) := by
    by_cases h : r = p
    · exact Or.inl ⟨h, by rwa [h, qp] at hx⟩
    by_cases k : r = m
    · exact Or.inr (Or.inl ⟨k, by rwa [k, qm] at hx⟩)
    exact Or.inr (Or.inr ⟨⟨h,k⟩, by rwa [qr r ⟨h,k⟩] at hx⟩)
  have ready (r : I) : Pays v L D r (value v r (Q r)) ∧
      Heads v r A (value v r (Q r)) ∧ Heads v r C (value v r (Q r)) := by
    by_cases h : r = p
    · subst r
      rw [qp]
      exact ⟨pa, fun x _ => mono_value nn p (erase_subset x A), atP⟩
    by_cases k : r = m
    · subst r
      rw [qm]
      exact ⟨mc, atM, fun x _ => mono_value nn m (erase_subset x C)⟩
    rw [qr r ⟨h,k⟩]
    exact ⟨R.paid r ⟨h,k⟩, out r ⟨h,k⟩⟩
  apply exists_efx_of_bundles v Q
  · intro g
    by_cases hg : g ∈ F
    · rcases (part g).mp hg with ha | hc
      · exact ⟨p, qp.symm ▸ ha⟩
      · exact ⟨m, qm.symm ▸ hc⟩
    obtain ⟨r, hr, h⟩ := R.cover g hg
    exact ⟨r, by rwa [qr r hr]⟩
  · intro r s g hr hs
    rcases casesAt r g hr with ⟨hp,hx⟩ | ⟨hm,hx⟩ | ⟨ho,hx⟩ <;>
      rcases casesAt s g hs with ⟨hp',hy⟩ | ⟨hm',hy⟩ | ⟨ho',hy⟩
    · exact hp.trans hp'.symm
    · exact (sep g hx hy).elim
    · exact (R.free _ ho' g hy ((part g).mpr (Or.inl hx))).elim
    · exact (sep g hy hx).elim
    · exact hm.trans hm'.symm
    · exact (R.free _ ho' g hy ((part g).mpr (Or.inr hx))).elim
    · exact (R.free _ ho g hx ((part g).mpr (Or.inl hy))).elim
    · exact (R.free _ ho g hx ((part g).mpr (Or.inr hy))).elim
    · exact R.uniq r s ho ho' g hx hy
  · intro i j
    obtain ⟨pay, ha, hc⟩ := ready i
    by_cases jp : j = p
    · rw [jp, qp]; exact ha
    by_cases jm : j = m
    · rw [jm, qm]; exact hc
    rw [qr j ⟨jp,jm⟩]
    rcases R.shape j ⟨jp,jm⟩ with e | ⟨x,e⟩ | ⟨x,y,e,cx,cy⟩
    · rw [e]; exact pay.2
    · rw [e]
      exact bare_heads (sum_nonneg (fun g _ => nn i g))
    · rw [e]
      exact pair_heads nn ((cx i).trans pay.1) ((cy i).trans pay.1)

/-- The private sponsor at m buys every alternate-triple head. Either
both atoms are in the true low side, or one is free and its h-pair pays.
The premise about the low side is a price inequality, not its remount. -/
theorem low_side_heads (nn : ∀ i g, 0 ≤ v i g) (r : I) (h s : G) (U : Finset G)
    (three : D.card = 3) (low : value v r U ≤ v r h)
    (top : ∀ x ∈ D, v r x ≤ v r h) (sponsor : v r h ≤ v r s)
    (free : ∀ x ∈ D, x ∉ U → v r h + v r x ≤ v r s) :
    Heads v r D (v r s) := by
  intro z hz
  have two : (D.erase z).card = 2 := by rw [card_erase_of_mem hz, three]
  obtain ⟨x,y,hxy,eq⟩ := card_eq_two.mp two
  have hx : x ∈ D := (erase_subset z D) (by rw [eq]; simp)
  have hy : y ∈ D := (erase_subset z D) (by rw [eq]; simp)
  rw [eq]
  by_cases xu : x ∈ U
  · by_cases yu : y ∈ U
    · have sub : ({x,y} : Finset G) ⊆ U := by
        intro g hg
        rcases mem_insert.mp hg with rfl | gg
        · exact xu
        · rwa [mem_singleton.mp gg]
      exact (mono_value nn r sub).trans (low.trans sponsor)
    simp only [value, sum_insert (show x ∉ ({y} : Finset G) by simpa using hxy), sum_singleton]
    exact (add_le_add_left (top x hx) _).trans (free y hy yu)
  simp only [value, sum_insert (show x ∉ ({y} : Finset G) by simpa using hxy), sum_singleton]
  rw [add_comm]
  exact (add_le_add_left (top y hy) _).trans (free x hx xu)

/-- If a central sponsor fails to buy even one head of A=P+i, that
very head is awarded at the failing centre, and the *removed* atom
pads the sponsor at the other. No atom of D is reused. -/
theorem expensive_head [Fintype G] (nn : ∀ i g, 0 ≤ v i g) {A : Finset G} {s d : G}
    (R : Rack v L D p m (insert s A) B) (three : A.card = 3)
    (different : s ∉ A) (cap : ∀ i g, g ∈ A → v i g ≤ L i)
    (ps : Pays v L D p (v p s)) (ms : Pays v L D m (v m s))
    (privacy : ∀ i, Other p m i → v i s ≤ value v i (B i))
    (hd : d ∈ A) (bad : v p s ≤ value v p (A.erase d)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  have two : (A.erase d).card = 2 := by rw [card_erase_of_mem hd, three]
  obtain ⟨x,y,_,eq⟩ := card_eq_two.mp two
  have hx : x ∈ A := (erase_subset d A) (by rw [eq]; simp)
  have hy : y ∈ A := (erase_subset d A) (by rw [eq]; simp)
  have oldm := ms.mono (atom_le nn m (show s ∈ ({s,d} : Finset G) by simp))
  have pay := ps.mono bad
  refine R.finish nn (A.erase d) {s,d} ?_ ?_ pay oldm ?_ ?_ ?_
  · intro g
    simp only [mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro (rfl|hg)
      · exact Or.inr (Or.inl rfl)
      by_cases h : g = d
      · exact Or.inr (Or.inr h)
      exact Or.inl ⟨h,hg⟩
    · rintro (⟨_,hg⟩|rfl|rfl)
      · exact Or.inr hg
      · exact Or.inl rfl
      · exact Or.inr hd
  · intro g hg hsg
    rcases mem_insert.mp hsg with gs | gd
    · exact different (gs ▸ (mem_erase.mp hg).2)
    exact (mem_erase.mp hg).1 (mem_singleton.mp gd)
  · exact pair_heads nn bad ((cap p d hd).trans pay.1)
  · rw [eq]
    exact pair_heads nn ((cap m x hx).trans oldm.1) ((cap m y hy).trans oldm.1)
  · intro i hi
    have paid := (R.paid i hi).1
    rw [eq]
    exact ⟨pair_heads nn ((cap i x hx).trans paid) ((cap i y hy).trans paid),
      pair_heads nn (privacy i hi) ((cap i d hd).trans paid)⟩

/-- The complete physical two-centre split, before looking for any
X source. Failing a completion, both centres buy all three P+i heads. -/
theorem centre_split [Fintype G] (nn : ∀ i g, 0 ≤ v i g) {A : Finset G} {s : G}
    (R : Rack v L D p m (insert s A) B) (three : A.card = 3)
    (different : s ∉ A) (cap : ∀ i g, g ∈ A → v i g ≤ L i)
    (ps : Pays v L D p (v p s)) (ms : Pays v L D m (v m s))
    (privacy : ∀ i, Other p m i → v i s ≤ value v i (B i)) :
    (∃ a : OwnerMap I G, IsEFX v a) ∨
      (Heads v p A (v p s) ∧ Heads v m A (v m s)) := by
  by_cases h : ∃ a : OwnerMap I G, IsEFX v a
  · exact Or.inl h
  right
  constructor
  · intro d hd
    exact le_of_not_gt (fun gt => h (expensive_head nn R three different cap ps ms privacy hd gt.le))
  · intro d hd
    exact le_of_not_gt (fun gt => h (expensive_head nn R.flip three different cap ms ps
      (fun i hi => privacy i hi.symm) hd gt.le))

/-- A guarded rack immediately completes. When P and b+i are already
paid, the only possible failure is a real noncentral a+i request. -/
theorem centre_or_request [Fintype G] (nn : ∀ i g, 0 ≤ v i g) {a b j s : G}
    (R : Rack v L D p m (insert s {a,b,j}) B)
    (three : ({a,b,j} : Finset G).card = 3)
    (different : s ∉ ({a,b,j} : Finset G))
    (cap : ∀ i g, g ∈ ({a,b,j} : Finset G) → v i g ≤ L i)
    (ps : Pays v L D p (v p s)) (ms : Pays v L D m (v m s))
    (privacy : ∀ i, Other p m i → v i s ≤ value v i (B i))
    (oldp : L p ≤ value v p {a,b}) (cheap : Heads v p D (L p))
    (oldP : ∀ i, Other p m i → value v i {a,b} ≤ value v i (B i))
    (oldb : ∀ i, Other p m i → value v i {b,j} ≤ value v i (B i)) :
    (∃ f : OwnerMap I G, IsEFX v f) ∨
      (Heads v p {a,b,j} (v p s) ∧ Heads v m {a,b,j} (v m s) ∧
       ∃ i, Other p m i ∧ value v i (B i) < value v i {a,j}) := by
  rcases centre_split nn R three different cap ps ms privacy with done | ⟨hP,hM⟩
  · exact Or.inl done
  by_cases request : ∃ i, Other p m i ∧ value v i (B i) < value v i {a,j}
  · exact Or.inr ⟨hP,hM,request⟩
  left
  have pp : Pays v L D p (value v p {a,b,j}) := by
    have sub : ({a,b} : Finset G) ⊆ {a,b,j} := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · simp
      · rw [mem_singleton.mp hx]; simp
    exact Pays.mono (v := v) (L := L) (D := D) (i := p)
      (w := L p) ⟨le_rfl,cheap⟩ (oldp.trans (mono_value nn p sub))
  refine R.finish nn {a,b,j} {s} ?_ ?_ pp ?_ ?_ ?_ ?_
  · intro x; simp only [mem_insert, mem_singleton]; exact or_comm
  · intro x hx hxs
    exact different ((mem_singleton.mp hxs) ▸ hx)
  · simpa only [value, sum_singleton] using ms
  · exact bare_heads (sum_nonneg (fun g _ => nn p g))
  · simpa only [value, sum_singleton] using hM
  · intro i hi
    refine ⟨?_, bare_heads (sum_nonneg (fun g _ => nn i g))⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with h|h|h
    · rw [h]
      exact (mono_value nn i (erase_insert_subset a {b,j})).trans (oldb i hi)
    · have sub : ({a,b,j} : Finset G).erase z ⊆ {a,j} := by
        intro x hx
        obtain ⟨hne,hx'⟩ := mem_erase.mp hx
        simp only [mem_insert, mem_singleton] at hx' ⊢
        rcases hx' with e|e|e
        · exact Or.inl e
        · exact (hne (e.trans h.symm)).elim
        · exact Or.inr e
      exact (mono_value nn i sub).trans
        (le_of_not_gt (fun gt => request ⟨i,hi,gt⟩))
    · have sub : ({a,b,j} : Finset G).erase z ⊆ {a,b} := by
        intro x hx
        obtain ⟨hne,hx'⟩ := mem_erase.mp hx
        simp only [mem_insert, mem_singleton] at hx' ⊢
        rcases hx' with e|e|e
        · exact Or.inl e
        · exact Or.inr e
        · exact (hne (e.trans h.symm)).elim
      exact (mono_value nn i sub).trans (oldP i hi)

#print axioms low_side_heads
#print axioms centre_or_request

/-! ## Exact path accounting, with the old packet discharged -/

def switched (B : I → Finset G) (σ : Equiv.Perm I) (r : I) (Y : Finset G) :
    I → Finset G := by
  classical
  exact fun i => if σ i = r then Y else B (σ i)

/-- Path permutation with a replacement packet. The old source is removed
first. This allows legitimate enlargement, but forbids retaining any second
copy of the released labels. -/
theorem Rack.switch (R : Rack v L D p m F B) {r : I} (hr : Other p m r)
    (σ : Equiv.Perm I) (fp : σ p = p) (fm : σ m = m)
    (Y F' : Finset G)
    (part : ∀ x, (x ∈ F ∨ x ∈ B r) ↔ (x ∈ F' ∨ x ∈ Y))
    (disj : ∀ x ∈ Y, x ∉ F') (shape : Regular v L D Y)
    (gain : ∀ i, Other p m i → value v i (B i) ≤ value v i (switched B σ r Y i)) :
    Rack v L D p m F' (switched B σ r Y) := by
  classical
  have move (i : I) (hi : Other p m i) : Other p m (σ i) :=
    ⟨fun e => hi.1 (σ.injective (e.trans fp.symm)),
      fun e => hi.2 (σ.injective (e.trans fm.symm))⟩
  have back (i : I) (hi : Other p m i) : Other p m (σ.symm i) := by
    constructor
    · intro he
      exact hi.1 ((σ.apply_symm_apply i).symm.trans ((congrArg σ he).trans fp))
    · intro he
      exact hi.2 ((σ.apply_symm_apply i).symm.trans ((congrArg σ he).trans fm))
  have out (j : I) (hj : Other p m j) (ne : j ≠ r) (x : G) (hx : x ∈ B j) :
      x ∉ F' ∧ x ∉ Y := by
    have h : ¬ (x ∈ F' ∨ x ∈ Y) := by
      intro h
      rcases (part x).mpr h with hf | hs
      · exact R.free j hj x hx hf
      · exact ne (R.uniq j r hj hr x hx hs)
    exact ⟨fun hg => h (Or.inl hg), fun hg => h (Or.inr hg)⟩
  refine ⟨R.sep, ?_, ?_, ?_, ?_, fun i hi => (R.paid i hi).mono (gain i hi)⟩
  · intro g hg
    by_cases hy : g ∈ Y
    · refine ⟨σ.symm r, back r hr, ?_⟩
      simpa [switched] using hy
    have h : ¬ (g ∈ F ∨ g ∈ B r) :=
      fun h => hy (((part g).mp h).resolve_left hg)
    obtain ⟨j,hj,hx⟩ := R.cover g (fun u => h (Or.inl u))
    have ne : j ≠ r := fun e => h (Or.inr (e ▸ hx))
    exact ⟨σ.symm j, back j hj, by simpa [switched, ne] using hx⟩
  · intro i hi x hx
    by_cases hit : σ i = r
    · exact disj x (by simpa [switched,hit] using hx)
    exact (out _ (move i hi) hit x (by simpa [switched,hit] using hx)).1
  · intro i j hi hj x hx hy
    apply σ.injective
    by_cases hit : σ i = r
    · by_cases hit' : σ j = r
      · exact hit.trans hit'.symm
      · exact ((out _ (move j hj) hit' x (by simpa [switched,hit'] using hy)).2
          (by simpa [switched,hit] using hx)).elim
    · by_cases hit' : σ j = r
      · exact ((out _ (move i hi) hit x (by simpa [switched,hit] using hx)).2
          (by simpa [switched,hit'] using hy)).elim
      exact R.uniq _ _ (move i hi) (move j hj) x
        (by simpa [switched,hit] using hx) (by simpa [switched,hit'] using hy)
  · intro i hi
    by_cases hit : σ i = r
    · simpa [switched,hit] using shape
    · simpa [switched,hit] using R.shape _ (move i hi)

theorem Rack.raise (R : Rack v L D p m F B) (q : G)
    (hq : ∀ i, Other p m i → v i q ≤ value v i (B i)) :
    Rack v (fun i => max (L i) (v i q)) D p m F B := by
  refine ⟨R.sep,R.cover,R.free,R.uniq,?_,?_⟩
  · intro r hr
    rcases R.shape r hr with hd|hb|⟨x,y,e,cx,cy⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr ⟨x,y,e,fun i => (cx i).trans (le_max_left _ _),
      fun i => (cy i).trans (le_max_left _ _)⟩)
  · intro i hi
    exact ⟨max_le (R.paid i hi).1 (hq i hi), (R.paid i hi).2⟩

theorem Rack.pad (nn : ∀ i g, 0 ≤ v i g) {e q : G} {r : I}
    (R : Rack v L D p m (insert e F) B) (hr : Other p m r) (bare : B r = {q})
    (fresh : e ∉ F) (cap : ∀ i, v i e ≤ L i)
    (hq : ∀ i, Other p m i → v i q ≤ value v i (B i)) :
    ∃ B' : I → Finset G, Rack v (fun i => max (L i) (v i q)) D p m F B' := by
  classical
  have nq : q ∉ insert e F := R.free r hr q (by simp [bare])
  refine ⟨_, (R.raise q hq).switch hr (Equiv.refl I) rfl rfl {q,e} F ?_ ?_ ?_ ?_⟩
  · intro x
    simp only [bare, mem_insert, mem_singleton]
    constructor
    · rintro ((h|h)|h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rintro (h|h|h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
  · intro x hx
    rcases mem_insert.mp hx with he | he
    · rw [he]; exact fun h => nq (mem_insert_of_mem h)
    · rw [mem_singleton.mp he]; exact fresh
  · exact Or.inr (Or.inr ⟨q,e,rfl,fun i => le_max_right _ _,
      fun i => (cap i).trans (le_max_left _ _)⟩)
  · intro i _
    by_cases eq : i = r
    · subst i
      apply mono_value nn r
      simp [switched,bare]
    simp [switched,eq]

/-- A path to the *actual* endpoint k. Every unmoved row is allowed equality.
No target-head bank is assumed; only the current price is protected. -/
structure Delivery (v : I → G → ℝ) (B : I → Finset G) (p m r k : I)
    (σ : Equiv.Perm I) (Y : Finset G) : Prop where
  fp : σ p = p
  fm : σ m = m
  last : σ k = r
  along : ∀ i, Other p m i → i ≠ k → value v i (B i) ≤ value v i (B (σ i))
  terminal : value v k (B k) ≤ value v k Y

omit [DecidableEq G] in
theorem Delivery.gain {r k : I} {σ : Equiv.Perm I} {Y : Finset G}
    (P : Delivery v B p m r k σ Y) (i : I) (hi : Other p m i) :
    value v i (B i) ≤ value v i (switched B σ r Y i) := by
  classical
  by_cases h : i = k
  · subst i
    simpa [switched, P.last] using P.terminal
  have ne : σ i ≠ r := fun e => h (σ.injective (e.trans P.last.symm))
  simpa [switched,ne] using P.along i hi h

/-- A general replacement along a real path; the old ticket can only
move into the reserve, not remain on the board as well. -/
theorem Rack.deliver {r k : I} {σ : Equiv.Perm I} {Y F' : Finset G}
    (R : Rack v L D p m F B) (hr : Other p m r) (P : Delivery v B p m r k σ Y)
    (part : ∀ x, (x ∈ F ∨ x ∈ B r) ↔ (x ∈ F' ∨ x ∈ Y))
    (disj : ∀ x ∈ Y, x ∉ F') (shape : Regular v L D Y) :
    Rack v L D p m F' (switched B σ r Y) :=
  R.switch hr σ P.fp P.fm Y F' part disj shape P.gain

/-- Give the bare s to p and the pair q+e to m. Only q, not s, is exposed.
The symmetric arrangement is obtained by flipping the rack. -/
theorem singleton_and_pad [Fintype G] (nn : ∀ i g, 0 ≤ v i g) {s q e : G}
    (R : Rack v L D p m {q,e,s} B) (sq : s ≠ q) (se : s ≠ e)
    (cap : ∀ i, v i e ≤ L i)
    (ps : Pays v L D p (v p s)) (mq : Pays v L D m (v m q))
    (pq : v p q ≤ v p s) (out : ∀ i, Other p m i → v i q ≤ value v i (B i)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  have paid := mq.mono (atom_le nn m (show q ∈ ({q,e} : Finset G) by simp))
  refine R.finish nn {s} {q,e} ?_ ?_ ?_ paid ?_ ?_ ?_
  · intro x
    simp only [mem_insert, mem_singleton]
    rw [← or_assoc, or_comm]
  · intro x hx
    rw [mem_singleton.mp hx]
    simp [sq,se]
  · simpa only [value, sum_singleton] using ps
  · rw [value, sum_singleton]
    exact pair_heads nn pq ((cap p).trans ps.1)
  · exact bare_heads (sum_nonneg (fun g _ => nn m g))
  · intro i hi
    exact ⟨bare_heads (sum_nonneg (fun g _ => nn i g)),
      pair_heads nn (out i hi) ((cap i).trans (R.paid i hi).1)⟩

/-- Without a path shift, charge e to the genuine q holder, award h+j to p
and put s at m. The larger q ceiling is imposed only in this branch. -/
theorem keep_bare [Fintype G] (nn : ∀ i g, 0 ≤ v i g) {s q e h j : G} {r : I}
    (R : Rack v L D p m (insert e (insert s {h,j})) B)
    (hr : Other p m r) (bare : B r = {q})
    (fresh : e ∉ insert s ({h,j} : Finset G)) (freshs : s ∉ ({h,j} : Finset G))
    (ce : ∀ i, v i e ≤ L i) (ch : ∀ i, v i h ≤ L i) (cj : ∀ i, v i j ≤ L i)
    (qpaid : ∀ i, Other p m i → v i q ≤ value v i (B i))
    (ph : Pays v L D p (value v p {h,j})) (ms : Pays v L D m (v m s))
    (pq : v p q ≤ value v p {h,j}) (mq : v m q ≤ v m s) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  obtain ⟨B',R'⟩ := R.pad nn hr bare fresh ce qpaid
  refine R'.finish nn {h,j} {s} ?_ ?_ ⟨max_le ph.1 pq, ph.2⟩ ?_ ?_ ?_ ?_
  · intro x
    simp only [mem_insert, mem_singleton]
    exact or_comm
  · intro x hx e'
    exact freshs ((mem_singleton.mp e') ▸ hx)
  · rw [value, sum_singleton]
    exact ⟨max_le ms.1 mq, ms.2⟩
  · exact bare_heads (sum_nonneg (fun g _ => nn p g))
  · rw [value, sum_singleton]
    exact pair_heads nn ((ch m).trans ms.1) ((cj m).trans ms.1)
  · intro i hi
    have pay := (le_max_left _ _).trans (R'.paid i hi).1
    exact ⟨pair_heads nn ((ch i).trans pay) ((cj i).trans pay),
      bare_heads (sum_nonneg (fun g _ => nn i g))⟩

/-- Releasing q to the reserve consumes both h and j. The path may
transport the D ticket, which still occurs exactly once. -/
theorem release_bare {s q e h j : G} {r k : I} {σ : Equiv.Perm I}
    (R : Rack v L D p m (insert e (insert s {h,j})) B)
    (hr : Other p m r) (bare : B r = {q})
    (fresh : e ∉ insert s ({h,j} : Finset G)) (freshs : s ∉ ({h,j} : Finset G))
    (ch : ∀ i, v i h ≤ L i) (cj : ∀ i, v i j ≤ L i)
    (path : Delivery v B p m r k σ {h,j}) :
    Rack v L D p m {q,e,s} (switched B σ r {h,j}) := by
  have nq : q ∉ insert e (insert s ({h,j} : Finset G)) := R.free r hr q (by simp [bare])
  refine R.deliver hr path ?_ ?_ (Or.inr (Or.inr ⟨h,j,rfl,ch,cj⟩))
  · intro x
    rw [bare, mem_singleton, mem_insert, mem_insert, mem_insert (a := x) (b := q),
        mem_insert (a := x) (b := e) (s := {s}), mem_singleton]
    constructor
    · rintro ((he|hs|hy)|hq)
      · exact Or.inl (Or.inr (Or.inl he))
      · exact Or.inl (Or.inr (Or.inr hs))
      · exact Or.inr hy
      · exact Or.inl (Or.inl hq)
    · rintro ((hq|he|hs)|hy)
      · exact Or.inr hq
      · exact Or.inl (Or.inl he)
      · exact Or.inl (Or.inr (Or.inl hs))
      · exact Or.inl (Or.inr (Or.inr hy))
  · intro x hx hbad
    simp only [mem_insert,mem_singleton] at hbad
    rcases hbad with he | he | he
    · exact nq (mem_insert_of_mem (mem_insert_of_mem (he ▸ hx)))
    · exact fresh (mem_insert_of_mem (he ▸ hx))
    · exact freshs (he ▸ hx)

/-- All four q/v comparisons of [1844] §2. Here s is the actual private v.
At p the displayed H purchase follows from h dominance of D's heads.
The input path only needs the strict a+j claim; h+j dominates a+j. -/
theorem bare_return [Fintype G] (nn : ∀ i g, 0 ≤ v i g)
    {s q e h j a : G} {r k : I} {σ : Equiv.Perm I}
    (R : Rack v (fun i => v i h) D p m (insert e (insert s {h,j})) B)
    (hr : Other p m r) (bare : B r = {q})
    (fresh : e ∉ insert s ({h,j} : Finset G)) (freshs : s ∉ ({h,j} : Finset G))
    (ce : ∀ i, v i e ≤ v i h) (cj : ∀ i, v i j ≤ v i h)
    (ha : v k a ≤ v k h) (hj : h ≠ j)
    (qpaid : ∀ i, Other p m i → v i q ≤ value v i (B i))
    (privacy : ∀ i, Other p m i → v i s ≤ value v i (B i))
    (cheap : Heads v p D (v p h)) (ps : v p h ≤ v p s)
    (ms : Pays v (fun i => v i h) D m (v m s))
    (path : Delivery v B p m r k σ {a,j}) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  let H := fun i => v i h
  have ph : Pays v H D p (v p h) := ⟨le_rfl,cheap⟩
  have ps' := ph.mono ps
  have phj := ph.mono (atom_le nn p (show h ∈ ({h,j} : Finset G) by simp))
  have qfree : q ∉ insert e (insert s ({h,j} : Finset G)) := R.free r hr q (by simp [bare])
  have qe : q ≠ e := fun h' => qfree (by rw [h']; simp)
  have qs : q ≠ s := fun h' => qfree (by rw [h']; simp)
  have es : e ≠ s := fun h' => fresh (by rw [h']; simp)
  by_cases direct : v p q ≤ value v p {h,j} ∧ v m q ≤ v m s
  · exact keep_bare nn R hr bare fresh freshs ce (fun _ => le_rfl) cj qpaid phj ms
      direct.1 direct.2
  have changeEnd : value v k {a,j} ≤ value v k {h,j} := by
    have hb : v k h + v k j = value v k {h,j} := by
      simp only [value, sum_insert (show h ∉ ({j} : Finset G) by simpa using hj), sum_singleton]
    rw [← hb]
    by_cases aj : a = j
    · subst a
      simp only [insert_eq_of_mem (mem_singleton_self j),value,sum_singleton]
      exact le_add_of_nonneg_left (nn _ _)
    simp only [value, sum_insert (show a ∉ ({j} : Finset G) by simpa using aj), sum_singleton]
    exact add_le_add_left ha _
  have shifted : Delivery v B p m r k σ {h,j} :=
    ⟨path.fp,path.fm,path.last,path.along,path.terminal.trans changeEnd⟩
  have R' := release_bare R hr bare fresh freshs (fun _ => le_rfl) cj shifted
  have qb (i) (hi : Other p m i) := (qpaid i hi).trans (shifted.gain i hi)
  have sb (i) (hi : Other p m i) := (privacy i hi).trans (shifted.gain i hi)
  by_cases mq : v m q ≤ v m s
  · have pq : value v p {h,j} < v p q := lt_of_not_ge (fun h' => direct ⟨h',mq⟩)
    exact singleton_and_pad nn R'.flip qs.symm es.symm ce ms (phj.mono pq.le) mq
      (fun i hi => qb i hi.symm)
  have mq' := (lt_of_not_ge mq).le
  by_cases pq : v p q ≤ v p s
  · exact singleton_and_pad nn R' qs.symm es.symm ce ps' (ms.mono mq') pq qb
  have pq' := (lt_of_not_ge pq).le
  have perm : ({q,e,s} : Finset G) = {s,e,q} := by
    ext x
    simp only [mem_insert, mem_singleton]
    rw [or_comm (a := x = q), ← or_assoc, or_comm (a := x = e) (b := x = s), or_assoc]
  rw [perm] at R'
  exact singleton_and_pad nn R' qs qe ce (ps'.mono pq') ms pq' sb

#print axioms bare_return

end
end EFXNPlusFive.CommonTopRepair

