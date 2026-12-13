import EFXNPlusFive.CommonThreeMove

/-! Two small central exits: charge an exposed bare label at t, or
leave it at its actual owner and move just the pad. -/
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

theorem padded_t (nn : ∀ i g, 0 ≤ v i g)
    (parts : Parts U {s} {w} {q,e}) (ce : ∀ i, v i e ≤ v i h)
    (ps : Pays v (fun i => v i h) D p (v p s))
    (mw : Pays v (fun i => v i h) D m (v m w))
    (tq : Pays v (fun i => v i h) D t (v t q))
    (pq : v p q ≤ v p s) (mq : v m q ≤ v m w)
    (out : ∀ i, OffThree p t m i → v i q ≤ value v i (V i)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  have high := tq.mono (atom_le nn t (show q ∈ ({q,e} : Finset G) by simp))
  have pos := (nn t h).trans high.1
  apply R0.finish nn {s} {w} {q,e} parts
  · simpa only [value,sum_singleton] using ps
  · simpa only [value,sum_singleton] using mw
  · exact high
  · rw [value,sum_singleton]
    exact ⟨bare_heads (nn _ _),pair_heads nn pq ((ce _).trans ps.1)⟩
  · rw [value,sum_singleton]
    exact ⟨bare_heads (nn _ _),pair_heads nn mq ((ce _).trans mw.1)⟩
  · exact ⟨bare_heads pos,bare_heads pos⟩
  intro i oi it
  have pi := (R0.paid i oi it).1
  exact ⟨bare_heads ((nn i h).trans pi),bare_heads ((nn i h).trans pi),
    pair_heads nn (out i ⟨oi,it⟩) ((ce i).trans pi)⟩

theorem prepad (nn : ∀ i g, 0 ≤ v i g)
    (parts : Parts U {s} {w} {h,z,y}) (hy : h ≠ y) (zy : z ≠ y)
    (cz : ∀ i, v i z ≤ v i h) (cy : ∀ i, v i y ≤ v i h)
    (ps : Pays v (fun i => v i h) D p (v p s))
    (mw : Pays v (fun i => v i h) D m (v m w))
    (th : Pays v (fun i => v i h) D t (value v t {h,z}))
    (hr : OffThree p t m r) (bare : V r = {q})
    (pq : v p q ≤ v p s) (mq : v m q ≤ v m w) (tq : v t q ≤ value v t {h,z})
    (out : ∀ i, OffThree p t m i → v i q ≤ value v i (V i)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  have st : s ∉ ({h,z,y} : Finset G) := parts.ph _ (by simp)
  have wt : w ∉ ({h,z,y} : Finset G) := parts.th _ (by simp)
  have sw : s ≠ w := fun eq => parts.pt s (mem_singleton_self _) (mem_singleton.mpr eq)
  have fresh : y ∉ ({s,w} : Finset G) := by
    simp only [mem_insert,mem_singleton,not_or] at st wt
    simp [Ne.symm st.2.2,Ne.symm wt.2.2]
  have rack : Rack v (fun i => v i h) D p m (insert y {s,w}) (swapIn V t {h,z}) := by
    apply R0.place_t
    · intro c
      rw [parts.cover];simp only [mem_insert,mem_singleton];tauto
    · intro c hc
      simp only [mem_insert,mem_singleton,not_or] at st wt
      rcases mem_insert.mp hc with eq|eq
      · rw [eq];simp [hy,Ne.symm st.1,Ne.symm wt.1]
      rw [mem_singleton.mp eq];simp [zy,Ne.symm st.2.1,Ne.symm wt.2.1]
    · exact .inr (.inr ⟨h,z,rfl,fun _ => le_rfl,cz⟩)
    exact th
  have here : swapIn V t {h,z} r = {q} := by rw [swapIn_off _ hr.2,bare]
  have paid (i : I) (oi : Other p m i) : v i q ≤ value v i (swapIn V t {h,z} i) := by
    by_cases it : i = t
    · rw [it,swapIn_self];exact tq
    rw [swapIn_off _ it];exact out i ⟨oi,it⟩
  obtain ⟨A,ok⟩ := rack.pad nn hr.1 here fresh cy paid
  apply ok.finish nn {s} {w}
  · intro c;simp
  · intro c hc;rw [mem_singleton.mp hc];simp [sw]
  · rw [value,sum_singleton];exact ⟨max_le ps.1 pq,ps.2⟩
  · rw [value,sum_singleton];exact ⟨max_le mw.1 mq,mw.2⟩
  · rw [value,sum_singleton];exact bare_heads (nn _ _)
  · rw [value,sum_singleton];exact bare_heads (nn _ _)
  intro i hi
  have cap := (nn i h).trans ((le_max_left _ _).trans (ok.paid i hi).1)
  exact ⟨bare_heads cap,bare_heads cap⟩

end ThreeRack
end EFXNPlusFive.CommonTopMenu
