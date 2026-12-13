import EFXNPlusFive.CommonSwapMixed

/-!
# The orientation is relative to the actual winning split [1545 §2]

One of the two original tests suffices. Try the corresponding high
pair first: if it is not wanted, its price on the whole desk buys the
opposite fourth packet, because the old triple is below h on the
inside. A high request exists, else the last three labels fit at p.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

def InsideHeads (v : I → G → ℝ) (O : I → Finset G) (t : I) (K : Finset G) : Prop :=
  ∀ i, Home v O t i → Heads v i K (value v i (O i))

def Facing (v : I → G → ℝ) (O V : I → Finset G) (p t m r : I)
    (h y : G) (K : Finset G) : Prop :=
  (∃ k σ, SwapPath v V p m r k σ {h,y}) ∧
    (∀ i, Other p m i → Home v O t i → Heads v i K (value v i (V i)))

namespace SwapPost
variable (s : SwapPost v C rank O p t m h u g a b x y w z B ρ V)
include s

theorem four_low (hi : Home v O t i ∨ i = p) :
    value v i (insert w {b,g,x}) ≤ value v i {h,w} := by
  have st := s.toSwapTable
  have free : w ∉ ({b,g,x} : Finset G) :=
    fun he => s.parts.pt w he (mem_insert_of_mem st.we)
  rw [pair_comm h w]
  simp only [value,sum_insert free,sum_insert (show w ∉ ({h} : Finset G) by
    simpa using st.rev.hy.symm),sum_singleton]
  exact add_le_add_right (s.low _ hi).1.le _

theorem headsH {l : ℝ} (yw : value v i {y,w} ≤ l) (hy : value v i {h,y} ≤ l)
    (hw : value v i {h,w} ≤ l) : Heads v i {h,y,w} l := by
  apply pad_heads s.trial.nn (card_pair s.toSwapTable.yw) yw
  intro c hc
  rw [pair_comm]
  rcases mem_insert.mp hc with eq|eq
  · rwa [eq]
  rwa [mem_singleton.mp eq]

theorem need (first : ∀ i, Other p m i → value v i {h,y} ≤ value v i (V i))
    (second : ∀ i, Other p m i → value v i {h,w} ≤ value v i (V i)) : False := by
  have st := s.toSwapTable
  have nn := s.trial.nn
  have high : v p h ≤ value v p {h,y,w} := atom_le nn _ (by simp)
  have mw := st.mW.le
  have main := s.headsH ((major_pair nn st.rev.hy (s.highest.best m _ st.yc)).trans mw)
    st.rev.mW.le mw
  apply s.trial.no
  refine s.rack.finish nn {h,y,w} {z}
    (by intro c; simp only [mem_insert,mem_singleton]; tauto)
    (by intro c hc hz;rw [mem_singleton.mp hz] at hc
        simp [st.zn s.highest.label,st.zn st.yc,st.zn st.wc] at hc)
    ⟨high,Heads.raise st.cheap high⟩ (by rw [value,sum_singleton];exact st.mz)
    (bare_heads ((nn p h).trans high)) (by rw [value,sum_singleton];exact main) ?_
  intro i hi
  exact ⟨s.headsH ((st.pair_old i).trans (s.floor i hi)) (first i hi) (second i hi),
    bare_heads ((nn i h).trans (s.rack.paid i hi).1)⟩

theorem face_one (ok : InsideHeads v O t (insert w {b,g,x})) :
    Facing v O V p t m (ρ.symm p) h y (insert w {b,g,x}) ∨
    Facing v O V p t m (ρ.symm p) h w (insert y {b,g,x}) := by
  by_cases ex : ∃ k, Other p m k ∧ value v k (V k) < value v k {h,y}
  · obtain ⟨k,ok',bid⟩ := ex
    exact .inl ⟨⟨k,s.supplier ok' bid.le⟩,fun i hi ti => Heads.raise (ok i ti) (s.floor i hi)⟩
  push Not at ex
  have other : ∃ k, Other p m k ∧ value v k (V k) < value v k {h,w} := by
    by_contra! no
    exact s.need ex no
  obtain ⟨k,hi,bid⟩ := other
  exact .inr ⟨⟨k,s.flip.supplier hi bid.le⟩,fun i hi ti =>
    heads_of_ge s.trial.nn ((s.flip.four_low (.inl ti)).trans (ex i hi))⟩

theorem face (ok : InsideHeads v O t (insert w {b,g,x}) ∨ InsideHeads v O t (insert y {b,g,x})) :
    Facing v O V p t m (ρ.symm p) h y (insert w {b,g,x}) ∨
    Facing v O V p t m (ρ.symm p) h w (insert y {b,g,x}) :=
  ok.elim s.face_one (fun other => (s.flip.face_one other).symm)

#print axioms face

end SwapPost
end EFXNPlusFive.CommonTopMenu
