import EFXNPlusFive.CommonThreePad

/-! Bare high supply on a three-vacancy desk. The uncovered high
comparison uses a fixed prepad orientation. After a real shift, the
unmoved central singletons and the actual exposed label are priced
separately in each of the three possible obstructions. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M U F : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s α : G}

namespace ThreeRack
variable (R0 : ThreeRack v h D p t m U V)
include R0

theorem bare_exit (nn : ∀ i g, 0 ≤ v i g)
    (parts : Parts U {s} {w} {h,z,y}) (hz : h ≠ z) (hy : h ≠ y) (zy : z ≠ y)
    (cz : ∀ i, v i z ≤ v i h) (cy : ∀ i, v i y ≤ v i h)
    (ps : Pays v (fun i => v i h) D p (v p s))
    (mw : Pays v (fun i => v i h) D m (v m w))
    (ts : Pays v (fun i => v i h) D t (v t s))
    (th : Pays v (fun i => v i h) D t (value v t {h,z}))
    (swp : v p s ≤ v p w) (swm : v m s ≤ v m w)
    (src : OffThree p t m r) (bare : V r = {q})
    (qs : ∀ i, OffThree p t m i → v i q ≤ value v i (V i))
    (ss : ∀ i, OffThree p t m i → v i s ≤ value v i (V i))
    (eq : ({z,y} : Finset G) = {f,e})
    (σ : Equiv.Perm I) (fp : σ p = p) (fm : σ m = m) (ft : σ t = t)
    (gain : ∀ i, OffThree p t m i → value v i (V i) ≤ value v i (switched V σ r {h,f} i)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  classical
  have cap (d) (fd : d ∈ ({f,e} : Finset G)) (i) : v i d ≤ v i h := by
    rw [←eq] at fd
    rcases mem_insert.mp fd with hd|hd
    · rw [hd]; exact cz i
    rw [mem_singleton.mp hd];exact cy i
  have cc := cap e (by simp)
  have ef : e ≠ f := by
    intro bad
    have n := card_pair zy
    rw [eq,bad] at n
    simp at n
  have he : h ≠ e := by
    intro bad
    have mem : h ∈ ({z,y} : Finset G) := by rw [eq,bad];simp
    simp [hz,hy] at mem
  have sw : s ≠ w := fun he' => parts.pt s (mem_singleton_self _) (mem_singleton.mpr he')
  have sup : s ∉ ({h,f,e} : Finset G) := by rw [←eq];exact parts.ph s (by simp)
  have wup : w ∉ ({h,f,e} : Finset G) := by rw [←eq];exact parts.th w (by simp)
  have qout := R0.free r src.1 src.2 q (by rw [bare];simp)
  rw [parts.cover,eq] at qout
  simp only [mem_insert,mem_singleton,not_or] at qout sup wup
  have next : ThreeRack v h D p t m {q,e,s,w} (switched V σ r {h,f}) := by
    apply R0.switch src σ fp fm ft _ _ _ _ (.inr (.inr ⟨h,f,rfl,fun _ => le_rfl,cap _ (by simp)⟩)) gain
    · intro x
      rw [parts.cover,eq,bare]
      simp only [mem_insert,mem_singleton];tauto
    intro x hx
    rcases mem_insert.mp hx with h'|f'
    · rw [h'];simp [he,Ne.symm qout.2.2.1,Ne.symm sup.1,Ne.symm wup.1]
    rw [mem_singleton.mp f']
    simp [ef.symm,Ne.symm qout.2.2.2.1,Ne.symm sup.2.1,Ne.symm wup.2.1]
  have sPart : Parts ({q,e,s,w} : Finset G) {q} {w} {s,e} := by
    refine ⟨fun _ => by simp only [mem_insert,mem_singleton];tauto,?_,?_,?_⟩
    · intro x hx;rw [mem_singleton.mp hx];exact fun h' => qout.2.1 (mem_singleton.mp h')
    · intro x hx;rw [mem_singleton.mp hx];simp [qout.1,qout.2.2.2.2]
    intro x hx;rw [mem_singleton.mp hx];simp [sw.symm,wup.2.2]
  by_cases pq : v p q ≤ v p s
  · by_cases mq : v m q ≤ v m w
    · by_cases tq : v t q ≤ value v t {h,z}
      · exact R0.prepad nn parts hy zy cz cy ps mw th src bare pq mq tq qs
      have qPart : Parts ({q,e,s,w} : Finset G) {s} {w} {q,e} := by
        refine ⟨fun _ => by simp only [mem_insert,mem_singleton];tauto,parts.pt,?_,?_⟩
        · intro x hx;rw [mem_singleton.mp hx];simp [Ne.symm qout.1,sup.2.2]
        intro x hx;rw [mem_singleton.mp hx];simp [Ne.symm qout.2.1,wup.2.2]
      exact next.padded_t nn qPart cc ps mw (th.mono (le_of_not_ge tq)) pq mq
        (fun i hi => (qs i hi).trans (gain i hi))
    have m' := le_of_not_ge mq
    exact next.padded_t nn sPart.swap cc (ps.mono swp) (mw.mono m') ts swp (swm.trans m')
      (fun i hi => (ss i hi).trans (gain i hi))
  have p' := le_of_not_ge pq
  exact next.padded_t nn sPart cc (ps.mono p') mw ts p' swm
    (fun i hi => (ss i hi).trans (gain i hi))

end ThreeRack
end EFXNPlusFive.CommonTopMenu
