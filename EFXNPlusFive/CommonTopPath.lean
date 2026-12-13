import EFXNPlusFive.CommonTopRepair

/-!
# The actual t-to-k move and the active exit of [1844]

The old T is not a slot on this board. Its seat t is a hole, with its old
utility recorded as W t. One shift installs either M intact or c+u. The
two shifts are alternatives, not a simultaneous mounting.
-/

namespace EFXNPlusFive.CommonTopRepair
open Finset
noncomputable section

variable {I G : Type*} [DecidableEq G]
variable {v : I → G → ℝ} {L W : I → ℝ} {D U : Finset G} {p m t k : I}
variable {B : I → Finset G} {σ : Equiv.Perm I}

/-- All occupied slots except t are genuine bare labels or D. The
three vacant positions p,m,t have no physical goods attached to them.
In particular the old T may overlap D and is never charged twice. -/
structure Stage (D U : Finset G) (p m t : I) (B : I → Finset G) : Prop where
  sep : p ≠ m
  vacant : Other p m t
  cover : ∀ g, g ∉ U → ∃ r, Other p m r ∧ r ≠ t ∧ g ∈ B r
  free : ∀ r, Other p m r → r ≠ t → ∀ g ∈ B r, g ∉ U
  uniq : ∀ r s, Other p m r → Other p m s → r ≠ t → s ≠ t →
    ∀ g ∈ B r, g ∈ B s → r = s
  shape : ∀ r, Other p m r → r ≠ t → B r = D ∨ ∃ z, B r = {z}
  actual : ∃ r, Other p m r ∧ r ≠ t ∧ B r = D

/-- The old t path with m avoided. W t is its old budget, never the
value of an overlapping T packet on the stage. At k only the endpoint
price remains to be checked. -/
structure Travel (v : I → G → ℝ) (W : I → ℝ) (B : I → Finset G)
    (p m t k : I) (σ : Equiv.Perm I) : Prop where
  fp : σ p = p
  fm : σ m = m
  last : σ k = t
  along : ∀ i, Other p m i → i ≠ k → W i ≤ value v i (B (σ i))

omit [DecidableEq G] in
theorem Travel.moves (P : Travel v W B p m t k σ) (i : I) (hi : Other p m i) :
    Other p m (σ i) :=
  ⟨fun e => hi.1 (σ.injective (e.trans P.fp.symm)),
    fun e => hi.2 (σ.injective (e.trans P.fm.symm))⟩

omit [DecidableEq G] in
theorem Travel.back (P : Travel v W B p m t k σ) (i : I) (hi : Other p m i) :
    Other p m (σ.symm i) := by
  constructor
  · intro he
    exact hi.1 ((σ.apply_symm_apply i).symm.trans ((congrArg σ he).trans P.fp))
  · intro he
    exact hi.2 ((σ.apply_symm_apply i).symm.trans ((congrArg σ he).trans P.fm))

/-- The two-hole rack, genuine endpoint packet, retained D and rowwise
payment certificate all refer to the very same new assignment. -/
structure Arrival (v : I → G → ℝ) (L W : I → ℝ) (D F Y : Finset G)
    (p m k : I) (Q : I → Finset G) : Prop where
  rack : Rack v L D p m F Q
  endpoint : Q k = Y
  retained : ∃ d, Other p m d ∧ d ≠ k ∧ Q d = D
  gain : ∀ i, Other p m i → W i ≤ value v i (Q i)

theorem Stage.install (S : Stage D U p m t B) (P : Travel v W B p m t k σ)
    (paid : ∀ i, Other p m i → Pays v L D i (W i))
    (Y F : Finset G) (part : ∀ g, g ∈ U ↔ g ∈ F ∨ g ∈ Y)
    (separate : ∀ g ∈ Y, g ∉ F) (regular : Regular v L D Y) (endpay : W k ≤ value v k Y) :
    Arrival v L W D F Y p m k (switched B σ t Y) := by
  classical
  let Q := switched B σ t Y
  have ending : Q k = Y := by simp [Q,switched,P.last]
  have miss (i : I) (ne : i ≠ k) : σ i ≠ t :=
    fun e => ne (σ.injective (e.trans P.last.symm))
  have eq (i : I) (ne : i ≠ k) : Q i = B (σ i) := by simp [Q,switched,miss i ne]
  have gain (i : I) (hi : Other p m i) : W i ≤ value v i (Q i) := by
    by_cases he : i = k
    · rw [he, ending]; exact endpay
    rw [eq i he]; exact P.along i hi he
  have hk : Other p m k := by
    have h := P.back t S.vacant
    rwa [← P.last, σ.symm_apply_apply] at h
  have strays (i : I) (hi : Other p m i) (ne : i ≠ k) (g : G) (hg : g ∈ Q i) :
      g ∉ U := by
    rw [eq i ne] at hg
    exact S.free _ (P.moves i hi) (miss i ne) g hg
  have home (i : I) (ne : i ≠ t) : σ.symm i ≠ k := by
    intro h
    exact ne ((σ.apply_symm_apply i).symm.trans ((congrArg σ h).trans P.last))
  have orig (i : I) (ne : i ≠ t) : Q (σ.symm i) = B i := by
    rw [eq _ (home i ne),σ.apply_symm_apply]
  change Arrival v L W D F Y p m k Q
  refine ⟨?_,ending,?_,gain⟩
  · refine ⟨S.sep,?_,?_,?_,?_,fun i hi => (paid i hi).mono (gain i hi)⟩
    · intro g hg
      by_cases gu : g ∈ U
      · exact ⟨k,hk,by rw [ending]; exact ((part g).mp gu).resolve_left hg⟩
      obtain ⟨r,hr,ne,hg'⟩ := S.cover g gu
      exact ⟨σ.symm r,P.back r hr,by rwa [orig r ne]⟩
    · intro i hi g hg
      by_cases he : i = k
      · rw [he,ending] at hg; exact separate g hg
      exact fun hf => strays i hi he g hg ((part g).mpr (Or.inl hf))
    · intro i j hi hj g hx hy
      by_cases ik : i = k
      · by_cases jk : j = k
        · exact ik.trans jk.symm
        rw [ik,ending] at hx
        exact (strays j hj jk g hy ((part g).mpr (Or.inr hx))).elim
      by_cases jk : j = k
      · rw [jk,ending] at hy
        exact (strays i hi ik g hx ((part g).mpr (Or.inr hy))).elim
      rw [eq i ik] at hx
      rw [eq j jk] at hy
      exact σ.injective (S.uniq _ _ (P.moves i hi) (P.moves j hj) (miss i ik) (miss j jk)
        g hx hy)
    · intro i hi
      by_cases h : i = k
      · rw [h,ending]; exact regular
      rw [eq i h]
      exact (S.shape _ (P.moves i hi) (miss i h)).imp_right Or.inl
  · obtain ⟨r,hr,ne,hd⟩ := S.actual
    exact ⟨σ.symm r,P.back r hr,home r ne,(orig r ne).trans hd⟩

/-- Distinctness of each of the six unseated labels. -/
structure Six (h u s c e j : G) : Prop where
  hfree : h ∉ ({u,s,c,e,j} : Finset G)
  ufree : u ∉ ({s,c,e,j} : Finset G)
  sfree : s ∉ ({c,e,j} : Finset G)
  cfree : c ∉ ({e,j} : Finset G)
  efree : e ≠ j

variable {h u s c e j : G}

theorem Six.skip (X : Six h u s c e j) :
    e ∉ insert s ({h,j} : Finset G) ∧ s ∉ ({h,j} : Finset G) := by
  obtain ⟨hh,_,hs,_,he⟩ := X
  simp only [mem_insert,mem_singleton,not_or] at hh hs ⊢
  exact ⟨⟨Ne.symm hs.2.1,Ne.symm hh.2.2.2.1,he⟩,Ne.symm hh.2.1,hs.2.2⟩

theorem Six.separate (X : Six h u s c e j) :
    ∀ g ∈ ({c,u} : Finset G), g ∉ insert e (insert s ({h,j} : Finset G)) := by
  obtain ⟨hh,hu,hs,hc,_⟩ := X
  simp only [mem_insert,mem_singleton,not_or] at hh hu hs hc ⊢
  intro g hg
  rcases hg with rfl|rfl
  · exact ⟨hc.1,Ne.symm hs.1,Ne.symm hh.2.2.1,hc.2⟩
  · exact ⟨hu.2.2.1,hu.1,Ne.symm hh.1,hu.2.2.2⟩

/-- The same t path supplies either M intact (leaving P+j and s) or c+u
(leaving e,s,h,j). Both are built from a single stage with actual D.
The special case k=t is allowed. -/
theorem two_mounts (S : Stage D {h,u,s,c,e,j} p m t B)
    (P : Travel v W B p m t k σ) (X : Six h u s c e j)
    (old : ∀ i, Other p m i → Pays v (fun r => v r h) D i (W i))
    (ucap : ∀ i, v i u ≤ v i h) (ccap : ∀ i, v i c ≤ v i h)
    (want : W k ≤ value v k {c,u}) :
    Arrival v (fun i => v i h) W D {s,c,e,j} {h,u} p m k (switched B σ t {h,u}) ∧
    Arrival v (fun i => v i h) W D (insert e (insert s {h,j})) {c,u} p m k
      (switched B σ t {c,u}) := by
  have hu : h ≠ u := fun eq => X.hfree (by rw [eq]; simp)
  have cu : c ≠ u := fun eq => X.ufree (by rw [← eq]; simp)
  have buy : W k ≤ value v k {h,u} := by
    apply want.trans
    simp only [value, sum_insert (show c ∉ ({u} : Finset G) by simpa using cu),
      sum_insert (show h ∉ ({u} : Finset G) by simpa using hu), sum_singleton]
    exact add_le_add_left (ccap k) _
  constructor
  · refine S.install P old {h,u} {s,c,e,j} ?_ ?_
      (Or.inr (Or.inr ⟨h,u,rfl,fun _ => le_rfl,ucap⟩)) buy
    · intro g; simp only [mem_insert,mem_singleton,or_left_comm,or_comm]
    · intro g hg
      rcases mem_insert.mp hg with eq|eq
      · rw [eq]; exact fun mem => X.hfree (mem_insert_of_mem mem)
      · rw [mem_singleton.mp eq]; exact X.ufree
  · refine S.install P old {c,u} (insert e (insert s {h,j})) ?_ X.separate
      (Or.inr (Or.inr ⟨c,u,rfl,ccap,ucap⟩)) want
    intro g; simp only [mem_insert,mem_singleton,or_left_comm,or_comm]

#print axioms two_mounts

variable {a b : G} {r z : I} {τ : Equiv.Perm I}

/-- The original two G guards and T guard survive a genuine D-to-a+j
exit. Every old D atom is *unseated*, and the strict buyer gains. -/
theorem active_exit
    (R : Rack v L D p m {s,a,b,j} B) (hr : Other p m r) (hd : B r = D)
    (hs : s ∉ ({a,b,j} : Finset G)) (hab : a ≠ b) (hjb : j ≠ b)
    (ca : ∀ i, v i a ≤ L i) (cj : ∀ i, v i j ≤ L i)
    (route : Delivery v B p m r z τ {a,j})
    (strict : value v z (B z) < value v z {a,j}) :
    ∃ Q : I → Finset G, Rack v L D p m (insert s (insert b D)) Q ∧
      Q z = {a,j} ∧ value v z (B z) < value v z (Q z) ∧
      (∀ i, Other p m i → value v i (B i) ≤ value v i (Q i)) ∧
      (∀ i, Other p m i → ∀ g ∈ D, g ∉ Q i) := by
  classical
  have part (g : G) :
      (g ∈ ({s,a,b,j} : Finset G) ∨ g ∈ B r) ↔
      (g ∈ insert s (insert b D) ∨ g ∈ ({a,j} : Finset G)) := by
    simp only [hd,mem_insert,mem_singleton,or_assoc,or_left_comm,or_comm]
  have sep (g : G) (hg : g ∈ ({a,j} : Finset G)) : g ∉ insert s (insert b D) := by
    have sub : g ∈ ({a,b,j} : Finset G) := by
      rcases mem_insert.mp hg with eq|eq
      · rw [eq]; simp
      · rw [mem_singleton.mp eq]; simp
    intro he
    rcases mem_insert.mp he with eq|he
    · exact hs (eq ▸ sub)
    rcases mem_insert.mp he with eq|hD
    · rcases mem_insert.mp hg with ga|gj
      · exact hab (ga.symm.trans eq)
      · exact hjb ((mem_singleton.mp gj).symm.trans eq)
    exact R.free r hr g (hd.symm ▸ hD) (mem_insert_of_mem sub)
  have A := R.deliver hr route part sep (Or.inr (Or.inr ⟨a,j,rfl,ca,cj⟩))
  have endq : switched B τ r {a,j} z = {a,j} := by simp [switched, route.last]
  refine ⟨_,A,endq,by rwa [endq],route.gain,?_⟩
  exact fun i hi g hg hq =>
    A.free i hi g hq (mem_insert_of_mem (mem_insert_of_mem hg))

#print axioms active_exit

end
end EFXNPlusFive.CommonTopRepair

