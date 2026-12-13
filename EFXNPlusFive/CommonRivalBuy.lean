import EFXNPlusFive.CommonRivalRack

/-! If every current X receipt buys all heads of the expanded D,
the original R head bank is enough to finish. Keep the real mixed
path and compare the two possible receipts at p. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O A B : I → Finset G} {C : Finset G} {rank : I → ℕ}
  {h u g a b z x y w q : G} {p t m i j k : I} {σ τ : Equiv.Perm I}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem missing_quad :
    ∃ l, InX v O p t l ∧ ∃ f ∈ insert b (Alt O t g z),
      value v l (A l) < value v l ((insert b (Alt O t g z)).erase f) := by
  classical
  by_contra all
  push Not at all
  let D := Alt O t g z
  let Q := insert b D
  let H : Finset G := {h,z}
  have bc := (R0.paid.active p (by simp)).2 R0.bp
  have zc := (R0.paid.active t (by simp)).2 R0.zt
  have hc := R0.highest.label
  have zd : z ∉ D := (R0.toTwoLow.stock_for_objection R0.zt).2.1
  have hd : h ∉ D := fun e =>
    disjoint_left.mp (R0.toTwoLow.stock_for_objection R0.zt).2.2.1 e R0.toTwoLow.at_m
  have bD : b ∉ D := fun e =>
    disjoint_left.mp (R0.toTwoLow.stock_for_objection R0.zt).2.2.2.1 e R0.bp
  have wc (c : G) (mem : c ∈ C) : w ≠ c := fun e => R0.wc (e.symm ▸ mem)
  have hb : h ≠ b := R0.he
  have zb : z ≠ b := (R0.distinct_pt R0.bp R0.zt).symm
  have wD : w ∉ D := fun e => R0.wc ((R0.toTwoLow.stock_for_objection R0.zt).1 e)
  have Hdis (f : G) (mem : f ∈ H) : f ∉ insert w Q := by
    simp only [H, mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · simp [Q,(wc _ hc).symm,hb,hd]
    simp [Q,(wc _ zc).symm,zb,zd]
  have Qdis (f : G) (mem : f ∈ Q) : f ∉ insert w H := by
    intro h'
    rcases mem_insert.mp h' with rfl|h'
    · exact wD ((mem_insert.mp mem).resolve_left (wc _ bc))
    exact Hdis f h' (mem_insert_of_mem mem)
  have partQ (f : G) :
      (f ∈ insert b (insert w H) ∨ f ∈ D) ↔ (f ∈ insert w H ∨ f ∈ Q) := by
    simp only [Q,mem_insert];tauto
  have partH (f : G) :
      (f ∈ insert b (insert w H) ∨ f ∈ D) ↔ (f ∈ insert w Q ∨ f ∈ H) := by
    simp only [Q,mem_insert];tauto
  have partHp (f : G) : f ∈ insert w H ↔ f ∈ H ∨ f ∈ ({w} : Finset G) := by
    simp only [mem_insert,mem_singleton];tauto
  have partQp (f : G) : f ∈ insert w Q ↔ f ∈ Q ∨ f ∈ ({w} : Finset G) := by
    simp only [mem_insert,mem_singleton];tauto
  have mQLow : value v m Q ≤ v m w := by
    have low := R0.toTwoLow.alt_low R0.paid_g R0.zt (R0.ends R0.slot) R0.inside
    calc
      value v m Q = v m b + value v m D := sum_insert bD
      _ ≤ value v m {h,b} := by rw [pair_price v m hb]; linarith
      _ ≤ v m w := (R0.dear (.inl rfl)).le
  obtain ⟨V,rack,same,rise⟩ := R0.mixed_rack
  have io : Other p m i := ⟨R0.xi.1,fun e => R0.xi.2 (e.symm ▸ R0.inside)⟩
  have active : V i = D := (same i R0.xi).trans (R0.pose.left R0.slot)
  have retain (l : I) (ol : Other p m l) (ne : l ≠ i) {G' : Finset G} :
      Regular v (fun c => v c h) G' (V l) := by
    right
    apply (rack.shape l ol).resolve_left
    intro eq
    have member : g ∈ D := mem_insert_self ..
    exact ne (rack.uniq _ _ ol io g (eq.symm ▸ member) (active.symm ▸ member))
  have heads (l : I) (ol : Other p m l) : Heads v l Q (value v l (V l)) := by
    by_cases home : Home v O t l
    · exact Heads.raise (R0.home_heads R0.initial l home) ((R0.pose.rise l).trans (rise l ol))
    exact Heads.raise (all l ⟨ol.1,home⟩) (rise l ol)
  have hp (l : I) : v l h ≤ value v l H := atom_le R0.trial.nn l (mem_insert_self ..)
  have hHeads (l : I) {u' : ℝ} (cost : v l h ≤ u') : Heads v l H u' :=
    pair_heads R0.trial.nn cost ((R0.highest.best l z zc).trans cost)
  have wMh : v m h ≤ v m w := R0.mh
  have nonnegW : ∀ l, 0 ≤ v l w := fun l => R0.trial.nn l w
  by_cases pq : value v p Q ≤ value v p H
  · have r' : Rack v (fun l => v l h) Q p m (insert w H) (switched V (Equiv.refl I) i Q) := by
      apply rack.reticket io (Equiv.refl I) rfl rfl Q (insert w H)
      · simpa only [active] using partQ
      · exact Qdis
      · exact .inl rfl
      · exact fun l ol ne => retain l ol ne
      · intro l ol
        apply Heads.raise (heads l ol)
        by_cases eq : l = i
        · subst l
          rw [active]
          simpa [switched] using mono_value R0.trial.nn i (subset_insert b D)
        simp [switched,eq]
      · intro l ol
        by_cases eq : l = i
        · subst l
          rw [active]
          simpa [switched] using mono_value R0.trial.nn i (subset_insert b D)
        simp [switched,eq]
    apply R0.trial.no
    apply r'.finish R0.trial.nn H {w} partHp
    · intro f hf
      exact fun hs => Hdis f hf (mem_insert.mpr (.inl (mem_singleton.mp hs)))
    · exact ⟨hp p,heads_of_ge R0.trial.nn pq⟩
    · simpa [value] using (show Pays v (fun l => v l h) Q m (v m w) from
        ⟨wMh,heads_of_ge R0.trial.nn mQLow⟩)
    · exact bare_heads (sum_nonneg fun f _ => R0.trial.nn p f)
    · simpa [value] using hHeads m wMh
    · intro l ol
      exact ⟨hHeads l (r'.paid l ol).1,bare_heads (sum_nonneg fun f _ => R0.trial.nn l f)⟩
  obtain ⟨l,lx,path,want⟩ := R0.exit
  have za : z ≠ a := (R0.distinct_pt R0.ap R0.zt).symm
  have hit : value v l (A l) ≤ value v l H :=
    want.le.trans (major_pair R0.trial.nn (R0.hz_ne R0.zt)
      (R0.highest.best l a ((R0.paid.active p (by simp)).2 R0.ap)))
  obtain ⟨π,del,_⟩ := R0.x_delivery same R0.xi path hit
  have r' : Rack v (fun l => v l h) Q p m (insert w Q) (switched V π i H) := by
    apply rack.reticket io π del.fp del.fm H (insert w Q)
    · simpa only [active] using partH
    · exact Hdis
    · exact .inr (.inr ⟨h,z,rfl,fun l => le_rfl,fun l => R0.highest.best l z zc⟩)
    · exact fun l ol ne => retain l ol ne
    · exact fun l ol => Heads.raise (heads l ol) (del.gain l ol)
    · exact del.gain
  apply R0.trial.no
  apply r'.finish R0.trial.nn Q {w} partQp
  · intro f hf
    exact fun hs => Qdis f hf (mem_insert.mpr (.inl (mem_singleton.mp hs)))
  · exact ⟨(hp p).trans (le_of_not_ge pq),self_heads R0.trial.nn p Q⟩
  · simpa [value] using (show Pays v (fun l => v l h) Q m (v m w) from
      ⟨wMh,heads_of_ge R0.trial.nn mQLow⟩)
  · exact bare_heads (sum_nonneg fun f _ => R0.trial.nn p f)
  · simpa [value] using heads_of_ge R0.trial.nn mQLow
  · intro l ol
    exact ⟨(r'.paid l ol).2,bare_heads (sum_nonneg fun f _ => R0.trial.nn l f)⟩

end Rivals
#print axioms Rivals.missing_quad
end EFXNPlusFive.CommonTopMenu
