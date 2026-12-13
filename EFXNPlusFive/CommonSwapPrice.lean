import EFXNPlusFive.CommonSwapTable

/-!
# Two actual central comparisons [1545,1547]

The same mounted mixed ticket witnesses both comparisons. No recovery
of the original orientation or assumptions on the p price of a+u.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

theorem swap_centres (nn : ∀ i c, 0 ≤ v i c)
    (rack : Rack v (fun i => v i h) D p m (insert y (insert z {h,w})) A)
    (fresh : y ∉ insert z ({h,w} : Finset G)) (zfree : z ∉ ({h,w} : Finset G))
    (cy : ∀ i, v i y ≤ v i h) (cw : ∀ i, v i w ≤ v i h)
    (cheap : Heads v p D (v p h))
    (bill : Pays v (fun i => v i h) D m (v m z))
    (priv : ∀ i, Other p m i → v i z ≤ value v i (A i))
    (high : v p z ≤ value v p {h,w}) : ∃ a : OwnerMap I G, IsEFX v a := by
  have hp : v p h ≤ value v p {h,w} := atom_le nn _ (by simp)
  have zm : v m z ≤ value v m {z,y} := atom_le nn _ (by simp)
  refine rack.finish nn {h,w} {z,y} ?_ ?_ ⟨hp,Heads.raise cheap hp⟩ (bill.mono zm)
    (pair_heads nn high ((cy p).trans hp))
    (pair_heads nn (bill.1.trans zm) ((cw m).trans (bill.1.trans zm))) ?_
  · intro e'; simp only [mem_insert,mem_singleton]; tauto
  · intro c hc e'
    rcases mem_insert.mp e' with rfl|h'
    · exact zfree hc
    exact fresh (mem_insert_of_mem (mem_singleton.mp h' ▸ hc))
  intro i hi
  have top := (rack.paid i hi).1
  exact ⟨pair_heads nn top ((cw i).trans top),pair_heads nn (priv i hi) ((cy i).trans top)⟩

namespace SwapTable
variable (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
include s

theorem pz : Pays v (fun i => v i h) {b,g,x} p (v p z) :=
  ⟨s.ph,Heads.raise s.cheap s.ph⟩

theorem mW : value v m {h,w} < v m z := by
  obtain ⟨_,_,cur,_⟩ := s.mount
  exact lt_of_not_ge fun e' => s.trial.no (swap_centres s.trial.nn cur.rack.flip
    s.six.skip.1 s.six.skip.2 (fun i => s.highest.best i _ s.yc)
    (fun i => s.highest.best i _ s.wc) s.cheapM s.pz
    (fun i hi => (s.priv i hi.2).trans ((s.bigger i hi.symm).trans (cur.gain i hi.symm))) e')

theorem mh : v m h ≤ v m z := (atom_le s.trial.nn _ (show h ∈ ({h,w} : Finset G) by simp)).trans s.mW.le

theorem mz : Pays v (fun i => v i h) {b,g,x} m (v m z) :=
  ⟨s.mh,Heads.raise s.cheapM s.mh⟩

theorem pW : value v p {h,w} < v p z := by
  obtain ⟨_,_,cur,_⟩ := s.mount
  exact lt_of_not_ge fun e' => s.trial.no (swap_centres s.trial.nn cur.rack
    s.six.skip.1 s.six.skip.2 (fun i => s.highest.best i _ s.yc)
    (fun i => s.highest.best i _ s.wc) s.cheap s.mz
    (fun i hi => (s.priv i hi.1).trans ((s.bigger i hi).trans (cur.gain i hi))) e')

theorem pair_old (i : I) : value v i {y,w} ≤ value v i (O i) := by
  rw [← s.yz]; exact s.paid.efx _ t _ s.label

theorem y_at_M : value v m {u,y} ≤ v m z :=
  (major_pair s.trial.nn s.hy (s.highest.best m _ s.uc)).trans s.rev.mW.le

theorem head_N {l : ℝ} (pair : value v i {y,w} ≤ l) (hy : value v i {u,y} ≤ l)
    (hw : value v i {u,w} ≤ l) : Heads v i {u,y,w} l := by
  apply pad_heads s.trial.nn (card_pair s.yw) pair
  intro e' he
  rw [pair_comm]
  rcases mem_insert.mp he with eq|eq
  · rwa [eq]
  rwa [mem_singleton.mp eq]

theorem at_M : Heads v m {u,y,w} (v m z) :=
  s.head_N ((major_pair s.trial.nn s.rev.hy (s.highest.best m _ s.yc)).trans s.mW.le)
    s.y_at_M s.rev.y_at_M

#print axioms mW
#print axioms pW

end SwapTable
end EFXNPlusFive.CommonTopMenu
