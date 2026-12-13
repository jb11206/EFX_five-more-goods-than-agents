import EFXNPlusFive.CommonInnerRack
import EFXNPlusFive.CommonReverseFrame

/-! A genuine inventory rack with reserve z+S becomes the physical
two-centre tray of the existing source-return theorem. This is only
an interface: all other prices and receipts are literally unchanged. -/
namespace EFXNPlusFive.CommonTopRepair
open Finset Quartet CommonTopMenu CommonJoint CommonReach CommonOutside

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype G]
variable {v : I → G → ℝ} {A : I → Finset G} {C D S : Finset G}
  {p m : I} {z h : G}

noncomputable def mountCentres (A : I → Finset G) (p m : I) (z : G) (S : Finset G) : I → Finset G :=
  swapIn (swapIn A p {z}) m S

theorem Rack.make_frame (rack : Rack v (fun i => v i h) D p m (insert z S) A)
    (nn : ∀ i x, 0 ≤ v i x) (top : Highest v C h) (sz : S.card = 3) (zS : z ∉ S) (sc : S ⊆ C)
    (light : ∀ i, Other p m i → Light C D (A i))
    (paidP : Pays v (fun i => v i h) D p (v p z))
    (paidM : Pays v (fun i => v i h) D m (v m z))
    (privacy : ∀ i, Other p m i → v i z ≤ value v i (A i))
    (no : ¬ ∃ f : OwnerMap I G, IsEFX v f) :
    Frame v C S D h z (mountCentres A p m z S) p m := by
  let Q := mountCentres A p m z S
  have pp : Q p = {z} := by
    change swapIn (swapIn A p {z}) m S p = {z}
    rw [swapIn_off _ rack.sep,swapIn_self]
  have mm : Q m = S := swapIn_self _ _ _
  have off (i : I) (hi : Other p m i) : Q i = A i :=
    (swapIn_off _ hi.2).trans (swapIn_off _ hi.1)
  have full : Realised Q := by
    constructor
    · intro x
      by_cases reserve : x ∈ insert z S
      · rcases mem_insert.mp reserve with rfl|h
        · exact ⟨p,by simp [pp]⟩
        exact ⟨m,mm.symm ▸ h⟩
      obtain ⟨i,io,h⟩ := rack.cover x reserve
      exact ⟨i,(off i io).symm ▸ h⟩
    intro i j x xi xj
    by_cases ip : i = p
    · subst i
      have xz := mem_singleton.mp (pp ▸ xi)
      subst x
      by_cases jp : j = p
      · exact jp.symm
      by_cases jm : j = m
      · subst j
        exact (zS (mm ▸ xj)).elim
      exact (rack.free j ⟨jp,jm⟩ z ((off j ⟨jp,jm⟩) ▸ xj) (mem_insert_self _ _)).elim
    by_cases im : i = m
    · subst i
      have inS : x ∈ S := mm ▸ xi
      by_cases jp : j = p
      · subst j
        exact (zS ((mem_singleton.mp (pp ▸ xj)) ▸ inS)).elim
      by_cases jm : j = m
      · exact jm.symm
      exact (rack.free j ⟨jp,jm⟩ x ((off j ⟨jp,jm⟩) ▸ xj) (mem_insert_of_mem inS)).elim
    by_cases jp : j = p
    · subst j
      have xz := mem_singleton.mp (pp ▸ xj)
      subst x
      exact (rack.free i ⟨ip,im⟩ z ((off i ⟨ip,im⟩) ▸ xi) (mem_insert_self _ _)).elim
    by_cases jm : j = m
    · subst j
      exact (rack.free i ⟨ip,im⟩ x ((off i ⟨ip,im⟩) ▸ xi) (mem_insert_of_mem (mm ▸ xj))).elim
    exact rack.uniq i j ⟨ip,im⟩ ⟨jp,jm⟩ x ((off i ⟨ip,im⟩) ▸ xi) ((off j ⟨jp,jm⟩) ▸ xj)
  refine ⟨⟨nn,top,full,mm,sz,sc,?_⟩,rack.sep,pp,paidP,paidM,?_,no⟩
  · intro i im
    by_cases ip : i = p
    · subst i
      exact Or.inr (Or.inr ⟨z,pp⟩)
    change Light C D (Q i)
    rw [off i ⟨ip,im⟩]
    exact light i ⟨ip,im⟩
  intro i ip im
  change Covers v h D i (value v i (Q i)) ∧ v i z ≤ value v i (Q i)
  rw [off i ⟨ip,im⟩]
  exact ⟨rack.paid i ⟨ip,im⟩,privacy i ⟨ip,im⟩⟩

#print axioms Rack.make_frame
end EFXNPlusFive.CommonTopRepair
