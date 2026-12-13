import EFXNPlusFive.CommonTopPath
import EFXNPlusFive.ThreeInventory
import EFXNPlusFive.EarlyReduction

/-!
# The forbidden R return in [1844] §2

The selector here ranges only over PaidThree allocations on this fixed
physical core. Neither global optimality nor a different priority is used.
The old pair M can move intact during the t path.
-/

namespace EFXNPlusFive.CommonTopRepair
open Finset
noncomputable section

variable {I G : Type*} [decG : DecidableEq G]
variable {v : I → G → ℝ} {W : I → ℝ} {D : Finset G} {p m t k : I}
variable {B : I → Finset G} {σ : Equiv.Perm I}
variable {h u s a b j : G}

/-- The whole old core, including the single free b, and excluding s. -/
def core8 (D : Finset G) (h u a b j : G) : Finset G :=
  insert h (insert u (insert a (insert b (insert j D))))

/-- Before permuting, put s, M and a+j into the three vacancies.
The value of a dummy B at those slots is irrelevant. -/
def placed (B : I → Finset G) (p m t : I) (h u s a j : G) : I → Finset G := by
  classical
  exact fun r => if r = p then {s} else if r = m then {h,u}
    else if r = t then {a,j} else B r

theorem Stage.placed_t (S : Stage D {h,u,s,a,b,j} p m t B) :
    placed B p m t h u s a j t = {a,j} := by
  classical
  simp [placed,S.vacant.1,S.vacant.2]

theorem Stage.placed_m (S : Stage D {h,u,s,a,b,j} p m t B) :
    placed B p m t h u s a j m = {h,u} := by
  classical
  simp [placed,S.sep.symm]

theorem placed_p (B : I → Finset G) (p m t : I) (h u s a j : G) :
    placed B p m t h u s a j p = {s} := by
  classical
  simp [placed]

theorem placed_other {i : I} (hi : Other p m i) (ne : i ≠ t) :
    placed B p m t h u s a j i = B i := by
  classical
  simp [placed,hi.1,hi.2,ne]

theorem Six.separators (X : Six h u s a b j) :
    s ∉ ({h,u} : Finset G) ∧ s ∉ ({a,j} : Finset G) ∧
    (∀ x ∈ ({a,j} : Finset G), x ∉ ({h,u} : Finset G)) ∧
    b ∉ ({h,u} : Finset G) ∧ b ∉ ({a,j} : Finset G) ∧ b ≠ s := by
  obtain ⟨hh,hu,hs,ha,hb⟩ := X
  simp only [mem_insert,mem_singleton,not_or] at hh hu hs ha ⊢
  refine ⟨⟨Ne.symm hh.2.1,Ne.symm hu.1⟩,⟨hs.1,hs.2.2⟩,?_,
    ⟨Ne.symm hh.2.2.2.1,Ne.symm hu.2.2.1⟩,⟨Ne.symm ha.1,hb⟩,Ne.symm hs.2.1⟩
  intro x hx
  rcases hx with rfl|rfl
  · exact ⟨Ne.symm hh.2.2.1,Ne.symm hu.2.1⟩
  · exact ⟨Ne.symm hh.2.2.2.2,Ne.symm hu.2.2.2⟩

theorem Stage.placed_inventory (S : Stage D {h,u,s,a,b,j} p m t B)
    (X : Six h u s a b j) :
    let Z := placed B p m t h u s a j
    (∀ x, x ≠ b → ∃ i, x ∈ Z i) ∧ (∀ i, b ∉ Z i) ∧
    (∀ i r x, x ∈ Z i → x ∈ Z r → i = r) := by
  classical
  let Z := placed B p m t h u s a j
  let U : Finset G := {h,u,s,a,b,j}
  have sp : Z p = {s} := placed_p _ _ _ _ _ _ _ _ _
  have sm : Z m = {h,u} := S.placed_m
  have st : Z t = {a,j} := S.placed_t
  have rest (i) (hi : Other p m i) (ne : i ≠ t) : Z i = B i := placed_other hi ne
  obtain ⟨smiss,stmiss,disjoint,bm,bt,bs⟩ := X.separators
  have xu (x : G) (hx : x ∉ U) (i) (hi : x ∈ Z i) :
      Other p m i ∧ i ≠ t ∧ x ∈ B i := by
    have ip : i ≠ p := by
      intro he; rw [he,sp] at hi
      exact hx (by rw [mem_singleton.mp hi]; simp [U])
    have im : i ≠ m := by
      intro he; rw [he,sm] at hi
      rcases mem_insert.mp hi with h'|h'
      · exact hx (by rw [h']; simp [U])
      · exact hx (by rw [mem_singleton.mp h']; simp [U])
    have it : i ≠ t := by
      intro he; rw [he,st] at hi
      rcases mem_insert.mp hi with h'|h'
      · exact hx (by rw [h']; simp [U])
      · exact hx (by rw [mem_singleton.mp h']; simp [U])
    exact ⟨⟨ip,im⟩,it,by rwa [rest i ⟨ip,im⟩ it] at hi⟩
  let slot (x : G) := if x = s then p else if x ∈ ({h,u} : Finset G) then m else t
  have tag (x : G) (hx : x ∈ U) (i) (hi : x ∈ Z i) : i = slot x := by
    by_cases ip : i = p
    · rw [ip,sp] at hi
      simp only [slot,ite_eq_left (mem_singleton.mp hi),ip]
    by_cases im : i = m
    · rw [im,sm] at hi
      have ns : x ≠ s := fun he => smiss (he ▸ hi)
      simp only [slot,ite_eq_right ns, ite_eq_left hi,im]
    by_cases it : i = t
    · rw [it,st] at hi
      have ns : x ≠ s := fun he => stmiss (he ▸ hi)
      simp only [slot,ite_eq_right ns,ite_eq_right (disjoint x hi),it]
    rw [rest i ⟨ip,im⟩ it] at hi
    exact (S.free i ⟨ip,im⟩ it x hi hx).elim
  change (∀ x, x ≠ b → ∃ i, x ∈ Z i) ∧ (∀ i, b ∉ Z i) ∧
    (∀ i r x, x ∈ Z i → x ∈ Z r → i = r)
  refine ⟨?_,?_,?_⟩
  · intro x ne
    by_cases hx : x ∈ U
    · simp only [U,mem_insert,mem_singleton] at hx
      rcases hx with he|he|he|he|he|he
      · exact ⟨m,by rw [he,sm]; simp⟩
      · exact ⟨m,by rw [he,sm]; simp⟩
      · exact ⟨p,by rw [he,sp]; simp⟩
      · exact ⟨t,by rw [he,st]; simp⟩
      · exact (ne he).elim
      · exact ⟨t,by rw [he,st]; simp⟩
    obtain ⟨i,hi,it,h⟩ := S.cover x hx
    exact ⟨i,by rwa [rest i hi it]⟩
  · intro i hi
    have it := tag b (by simp [U]) i hi
    have eq : slot b = t := by simp only [slot,ite_eq_right bs,ite_eq_right bm]
    rw [it,eq,st] at hi
    exact bt hi
  · intro i r x hi hr
    by_cases hx : x ∈ U
    · exact (tag x hx i hi).trans (tag x hx r hr).symm
    obtain ⟨io,it,hi'⟩ := xu x hx i hi
    obtain ⟨ro,rt,hr'⟩ := xu x hx r hr
    exact S.uniq i r io ro it rt x hi' hr'

theorem Stage.placed_shape (S : Stage D {h,u,s,a,b,j} p m t B)
    (X : Six h u s a b j) (three : D.card = 3) :
    let Z := placed B p m t h u s a j
    ∃ d, Other p m d ∧ d ≠ t ∧ Z d = D ∧
      ∀ i, i ≠ d → i ≠ m → i ≠ t → ∃ x, x ∉ core8 D h u a b j ∧ Z i = {x} := by
  let Z := placed B p m t h u s a j
  let U : Finset G := {h,u,s,a,b,j}
  obtain ⟨d,hd,dt,realD⟩ := S.actual
  have notD (x : G) (hx : x ∈ D) : x ∉ U :=
    S.free _ hd dt x (realD.symm ▸ hx)
  have outer (x : G) (hx : x ∉ D) (hu : x = s ∨ x ∉ U) :
      x ∉ core8 D h u a b j := by
    have off : x ∉ ({h,u,a,b,j} : Finset G) := by
      rintro h'
      rcases hu with he|he
      · rw [he] at h'
        obtain ⟨hsm,_,_,_,_,_⟩ := X.separators
        rcases mem_insert.mp h' with sh|h'
        · exact hsm (by rw [sh]; simp)
        rcases mem_insert.mp h' with su|h'
        · exact hsm (by rw [su]; simp)
        exact X.sfree h'
      · apply he
        rcases mem_insert.mp h' with e|h'
        · rw [e]; simp [U]
        rcases mem_insert.mp h' with e|h'
        · rw [e]; simp [U]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h'))
    simp only [core8,mem_insert,mem_singleton,not_or] at off ⊢
    exact ⟨off.1,off.2.1,off.2.2.1,off.2.2.2.1,off.2.2.2.2,hx⟩
  refine ⟨d,hd,dt,(placed_other hd dt).trans realD,?_⟩
  intro i id' im it
  by_cases ip : i = p
  · refine ⟨s,outer s (fun h' => notD s h' (by simp [U])) (Or.inl rfl),?_⟩
    rw [ip,placed_p]
  have hi : Other p m i := ⟨ip,im⟩
  rw [placed_other hi it]
  rcases S.shape i hi it with e|⟨x,eq⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by rw [three]; decide)
    exact (id' (S.uniq i d hi hd it dt x (e.symm ▸ hx) (realD.symm ▸ hx))).elim
  have hx : x ∈ B i := by simp [eq]
  have nd : x ∉ D := fun h' => id' (S.uniq i d hi hd it dt x hx (realD.symm ▸ h'))
  exact ⟨x,outer x nd (Or.inr (S.free _ hi it x hx)),eq⟩

/-- The original t path through the R seats. There is no requirement
that m be fixed: a receiver may receive M from that slot. -/
structure RPath (v : I → G → ℝ) (W : I → ℝ) (B : I → Finset G)
    (p m t k : I) (h u s a j : G) (σ : Equiv.Perm I) : Prop where
  pfix : σ p = p
  last : σ k = t
  along : ∀ i, i ≠ p → i ≠ k → W i ≤ value v i (placed B p m t h u s a j (σ i))


/-- Produce the actual forbidden 322: D, M and a+j, every outside label
bare, b the only spare. No Pareto or priority assumption is used here. -/
theorem r_return (S : Stage D {h,u,s,a,b,j} p m t B)
    (X : Six h u s a b j) (three : D.card = 3)
    (nn : ∀ i g, 0 ≤ v i g)
    (cap : ∀ i g, g ∈ core8 D h u a b j → v i g ≤ v i h)
    (old : ∀ i, Pays v (fun r => v r h) D i (W i))
    (pv : W p < v p s) (P : RPath v W B p m t k h u s a j σ)
    (want : W k < value v k {a,j}) :
    ∃ Q A, PaidThree v (core8 D h u a b j) A Q ∧
      (∀ i, W i ≤ value v i (Q i)) ∧ W p < value v p (Q p) ∧
      Q k = {a,j} ∧ Q (σ.symm m) = {h,u} ∧
      (∀ i, b ∉ Q i) ∧ ∀ x, x ≠ b → ∃ i, x ∈ Q i := by
  classical
  let Z := placed B p m t h u s a j
  let Q := fun i => Z (σ i)
  let C := core8 D h u a b j
  obtain ⟨d,hd,dt,dZ,others⟩ := S.placed_shape X three
  obtain ⟨supply,spare,uniq⟩ := S.placed_inventory X
  have sp : Z p = {s} := placed_p _ _ _ _ _ _ _ _ _
  have sm : Z m = {h,u} := S.placed_m
  have st : Z t = {a,j} := S.placed_t
  have sd : Z d = D := dZ
  have kp : Q k = {a,j} := by rw [show Q k = Z (σ k) from rfl,P.last,st]
  have pp : W p < value v p (Q p) := by
    rw [show Q p = Z (σ p) from rfl,P.pfix,sp,value,sum_singleton]
    exact pv
  have gain (i : I) : W i ≤ value v i (Q i) := by
    by_cases ip : i = p
    · subst i; exact pp.le
    by_cases ik : i = k
    · subst i; rw [kp]; exact want.le
    exact P.along i ip ik
  have sold (x : G) (ne : x ≠ b) : ∃ i, x ∈ Q i := by
    obtain ⟨i,hx⟩ := supply x ne
    refine ⟨σ.symm i,?_⟩
    change x ∈ placed B p m t h u s a j (σ (σ.symm i))
    rwa [σ.apply_symm_apply]
  have purchased (i : I) : Pays v (fun r => v r h) D i (value v i (Q i)) :=
    (old i).mono (gain i)
  have prices (i : I) (g : G) (hg : g ∈ C) : v i g ≤ value v i (Q i) :=
    (cap i g hg).trans (purchased i).1
  have literal : LiteralEFX v Q := by
    intro i r
    change Heads v i (Z (σ r)) (value v i (Q i))
    by_cases rd : σ r = d
    · rw [rd,sd]; exact (purchased i).2
    by_cases rm : σ r = m
    · rw [rm,sm]
      exact pair_heads nn (prices i h (by simp [C,core8])) (prices i u (by simp [C,core8]))
    by_cases rt : σ r = t
    · rw [rt,st]
      exact pair_heads nn (prices i a (by simp [C,core8])) (prices i j (by simp [C,core8]))
    obtain ⟨x,_,hx⟩ := others (σ r) rd rm rt
    rw [show Z (σ r) = {x} from hx]
    exact bare_heads (sum_nonneg (fun g _ => nn i g))
  let A : Finset I := {σ.symm d,σ.symm m,σ.symm t}
  have mem (i : I) : i ∈ A ↔ (σ i = d ∨ σ i = m ∨ σ i = t) := by
    simp only [A,mem_insert,mem_singleton,Equiv.eq_symm_apply]
  have mt : m ≠ t := S.vacant.2.symm
  have hu : h ≠ u := fun he => X.hfree (by rw [he];simp)
  have aj : a ≠ j := fun he => X.cfree (by rw [he];simp)
  refine ⟨Q,A,?_,gain,pp,kp,?_,fun i => spare (σ i),sold⟩
  · refine ⟨?_,?_,?_,?_,?_,prices,?_⟩
    · have n1 : σ.symm d ∉ ({σ.symm m, σ.symm t} : Finset I) := by
        simp [hd.2,dt]
      rw [show A = _ from rfl,card_insert_of_notMem n1,card_pair (σ.symm.injective.ne mt)]
    · intro i hi
      change 2 ≤ (Z (σ i)).card ∧ Z (σ i) ⊆ C
      rcases (mem i).mp hi with eq|eq|eq
      · rw [eq,sd,three]
        refine ⟨by decide,?_⟩
        intro x hx; simp [C,core8,hx]
      · rw [eq,sm,card_pair hu]
        refine ⟨le_rfl,?_⟩
        intro x hx
        rcases mem_insert.mp hx with h'|h'
        · rw [h']; simp [C,core8]
        · rw [mem_singleton.mp h']; simp [C,core8]
      · rw [eq,st,card_pair aj]
        refine ⟨le_rfl,?_⟩
        intro x hx
        rcases mem_insert.mp hx with h'|h'
        · rw [h']; simp [C,core8]
        · rw [mem_singleton.mp h']; simp [C,core8]
    · intro i hi
      rw [mem] at hi
      exact others (σ i) (fun e => hi (Or.inl e)) (fun e => hi (Or.inr (Or.inl e)))
        (fun e => hi (Or.inr (Or.inr e)))
    · exact fun x hx => sold x (fun eq => hx (by rw [eq];simp [core8]))
    · exact fun i r x hi hr => σ.injective (uniq _ _ x hi hr)
    · intro dec'
      cases Subsingleton.elim dec' decG
      exact literal
  · change Z (σ (σ.symm m)) = {h,u}
    rw [σ.apply_symm_apply,sm]

#print axioms r_return

/-- Exactly the [822] joint fixed-core domain. There is no assumption of
maximality against partial allocations on another core. -/
def Joint (v : I → G → ℝ) (C : Finset G) (Q : I → Finset G) : Prop :=
  ∃ A, PaidThree v C A Q

/-- A strict R request contradicts the fixed-domain selector. Updated
X prices W may be higher than the corresponding old receipts. -/
theorem r_exclusion {O : I → Finset G} {rank : I → ℕ}
    (S : Stage D {h,u,s,a,b,j} p m t B)
    (X : Six h u s a b j) (three : D.card = 3)
    (nn : ∀ i g, 0 ≤ v i g)
    (cap : ∀ i g, g ∈ core8 D h u a b j → v i g ≤ v i h)
    (old : ∀ i, Pays v (fun r => v r h) D i (W i))
    (pv : W p < v p s) (P : RPath v W B p m t k h u s a j σ)
    (sel : Early.PriorityMax rank (fun Q i => value v i (Q i))
      (Joint v (core8 D h u a b j)) O)
    (floor : ∀ i, value v i (O i) ≤ W i) :
    value v k {a,j} ≤ W k := by
  apply le_of_not_gt
  intro h'
  obtain ⟨Q,A,actual,gain,strict,_⟩ := r_return S X three nn cap old pv P h'
  obtain ⟨i,_,loss⟩ := sel Q ⟨A,actual⟩ p ((floor p).trans_lt strict)
  exact (not_lt_of_ge ((floor i).trans (gain i))) loss

#print axioms r_exclusion

end
end EFXNPlusFive.CommonTopRepair

