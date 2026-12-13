import EFXNPlusFive.CommonThreeArc
import EFXNPlusFive.CommonThreePrices

/-! [1237] §2. If the source is itself on an internal route to A, pay at the price of the best actual private start. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M U F : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s α : G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem Switch.lead_bare (turn : R0.Switch V ρ l) (prot : R0.Protection)
    (start : Starting v O t m a u d s)
    (best : ∀ d' f', Starting v O t m a u d' f' → v p f' ≤ v p s)
    (high : v p s < value v p {a,u}) (lead : Leads v O t m a u r)
    (bare : V r = {α}) (qs : ∀ i, OffThree p t m i → v i α ≤ value v i (V i))
    (eq : ({z,y} : Finset G) = {f,e}) (π : Equiv.Perm I)
    (fp : π p = p) (fm : π m = m) (ft : π t = t)
    (gain : ∀ i, OffThree p t m i → value v i (V i) ≤ value v i (switched V π r {h,f} i)) :
    False := by
  have actual := Switch.leads_start R0 turn lead bare qs
  have pa := (best _ _ actual).trans high.le
  have ma := (R0.private_prices prot actual).2.2.2.le
  have old := Switch.z_rack R0 turn
  have off := R0.y_off lead.1
  have αfree := old.free r off.1 off.2 α (by simp [bare])
  have cap (c : G) (hc : c ∈ ({f,e} : Finset G)) (n : I) : v n c ≤ v n h := by
    rw [←eq] at hc
    have ct : c ∈ O t := by
      rcases mem_insert.mp hc with h|h
      · rw [h];exact R0.zt
      rw [mem_singleton.mp h];exact R0.yt
    exact R0.highest.best n c (R0.tc ct)
  have ef : e ≠ f := by
    intro bad
    have n := card_pair R0.zy
    rw [eq,bad] at n
    simp at n
  have he : h ≠ e := by
    intro bad
    have mem : h ∈ ({z,y} : Finset G) := by rw [eq,bad];simp
    simp [R0.hz_ne R0.zt,R0.hz_ne R0.yt] at mem
  have part := R0.mixed_parts
  rw [eq] at part old αfree
  have disj (c : G) (hc : c ∈ ({h,f} : Finset G)) : c ∉ ({w,a,u,α,e} : Finset G) := by
    have all : c ∈ ({h,f,e} : Finset G) := by simpa only [mem_insert,mem_singleton] using
      (show c = h ∨ c = f ∨ c = e by simp only [mem_insert,mem_singleton] at hc;tauto)
    have nw : c ≠ w := fun h => part.th c (mem_singleton.mpr h) all
    have nau : c ∉ ({a,u} : Finset G) := fun h => part.ph c h all
    have na : c ≠ α := fun h => αfree (h ▸ (part.cover c).mpr (.inr (.inr all)))
    have ne : c ≠ e := by
      rcases mem_insert.mp hc with h|h
      · rw [h];exact he
      rw [mem_singleton.mp h];exact ef.symm
    simp only [mem_insert,mem_singleton] at nau ⊢;tauto
  have next := old.switch off π fp fm ft {h,f} {w,a,u,α,e} (by
    intro c;rw [part.cover,bare];simp only [mem_insert,mem_singleton];tauto)
    disj (.inr (.inr ⟨h,f,rfl,fun _ => le_rfl,cap _ (by simp)⟩)) gain
  have split : Parts ({w,a,u,α,e} : Finset G) {a,u} {w} {α,e} := by
    refine ⟨fun _ => by simp only [mem_insert,mem_singleton];tauto,part.pt,?_,?_⟩
    · intro c hc ee
      rcases mem_insert.mp ee with eq|eq
      · exact αfree (eq ▸ (part.cover c).mpr (.inl hc))
      exact part.ph _ hc (by rw [mem_singleton.mp eq];simp)
    intro c hc ee
    rcases mem_insert.mp ee with eq|eq
    · exact αfree (eq ▸ (part.cover c).mpr (.inr (.inl hc)))
    exact part.th _ hc (by rw [mem_singleton.mp eq];simp)
  have pm := (R0.j_pay_p prot start).mono high.le
  have mm : Pays v (fun i => v i h) {b,x,g} m (value v m {w}) := by
    simpa only [value,sum_singleton] using R0.j_pay_m
  have tm := (R0.j_pay_at t).mono (actual.gains.le.trans (atom_le R0.trial.nn t (mem_insert_self α {e})))
  have au (n : I) := R0.at_high (R0.pc R0.ap) R0.uc n
  have ae (n : I) {j : ℝ} (hh : v n h ≤ j) (cost : v n α ≤ j) : Heads v n {α,e} j :=
    pair_heads R0.trial.nn cost ((cap e (by simp) n).trans hh)
  apply R0.trial.no
  apply next.finish R0.trial.nn _ _ _ split pm mm tm
  · exact ⟨bare_heads ((R0.trial.nn p h).trans pm.1),ae p pm.1 pa⟩
  · exact ⟨Heads.raise (au m) mm.1,ae m mm.1 (by simpa only [value,sum_singleton] using ma)⟩
  · exact ⟨Heads.raise (au t) tm.1,bare_heads ((R0.trial.nn t h).trans tm.1)⟩
  intro n no nt
  have hn := (next.paid n no nt).1
  exact ⟨Heads.raise (au n) hn,bare_heads ((R0.trial.nn n h).trans hn),
    ae n hn ((qs n ⟨no,nt⟩).trans (gain n ⟨no,nt⟩))⟩

end Rivals
#print axioms Rivals.Switch.lead_bare
end EFXNPlusFive.CommonTopMenu
