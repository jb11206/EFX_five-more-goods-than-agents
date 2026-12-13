import EFXNPlusFive.CommonRivals
import EFXNPlusFive.CommonReach

/-! Terminal cardinalities, using original physical owners as representatives.
Only predecessor closure into the reached set is needed. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W V : I → Finset G} {C P T M J K U D N : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d l : I} {σ τ ρ : Equiv.Perm I}


namespace Wake
variable {S : Finset I}

def owners (C : Finset G) (O V : I → Finset G) (S : Finset I) : Finset I :=
  univ.filter fun i => ∃ j ∈ S, ∃ x ∈ V j, x ∉ C ∧ O i = {x}

omit [Fintype G] [DecidableEq I] in
theorem mem_owners : i ∈ owners C O V S ↔ ∃ j ∈ S, ∃ x ∈ V j, x ∉ C ∧ O i = {x} := by
  simp [owners]

omit [Fintype G] in
theorem named (s : PaidThree v C {p,t,m} O)
    (hj : j ∈ S) (mem : x ∈ V j) (xc : x ∉ C) :
    ∃ i ∈ owners C O V S, O i = {x} := by
  obtain ⟨i,hi⟩ := s.outside x xc
  have out : i ∉ ({p,t,m} : Finset I) := fun h => xc ((s.active i h).2 hi)
  obtain ⟨q,_,hq⟩ := s.bare i out
  rw [hq,mem_singleton] at hi
  subst q
  exact ⟨i,mem_owners.mpr ⟨j,hj,x,mem,xc,hq⟩,hq⟩

omit [Fintype G] in
theorem off (s : PaidThree v C {p,t,m} O) (hi : i ∈ owners C O V S) :
    i ∉ ({p,t,m} : Finset I) := by
  obtain ⟨_,_,x,_,xc,eq⟩ := mem_owners.mp hi
  exact fun a => xc ((s.active i a).2 (by rw [eq];simp))

omit [Fintype G] in
theorem enough (s : PaidThree v C {p,t,m} O)
    (uniq : ∀ i ∈ S, ∀ j ∈ S, ∀ x, x ∈ V i → x ∈ V j → i=j) :
    S.card ≤ (owners C O V S).card + (S.filter fun j => V j ⊆ C).card := by
  classical
  let R := S.filter fun j => ¬ V j ⊆ C
  have pick (j : ↥R) : ∃ i x, i ∈ owners C O V S ∧ O i = {x} ∧ x ∈ V j := by
    obtain ⟨hj,nc⟩ := mem_filter.mp j.2
    obtain ⟨x,xj,xc⟩ := not_subset.mp nc
    obtain ⟨i,hi,eq⟩ := named s hj xj xc
    exact ⟨i,x,hi,eq,xj⟩
  choose f g hf using pick
  have inj : Function.Injective f := by
    intro j k eq
    have he := (hf j).2.1
    rw [eq,(hf k).2.1,singleton_inj] at he
    exact Subtype.ext (uniq _ (mem_filter.mp j.2).1 _ (mem_filter.mp k.2).1
      (g j) (hf j).2.2 (he ▸ (hf k).2.2))
  have sub : R.attach.image f ⊆ owners C O V S := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (hf j).1
  have count := card_le_card sub
  rw [card_image_of_injective _ inj,card_attach] at count
  have all : (S.filter fun j => V j ⊆ C).card + R.card = S.card :=
    card_filter_add_card_filter_not _
  omega

theorem split (s : Trial v C rank {p,t,m} O)
    (start : p ∈ S) (uniq : ∀ i ∈ S, ∀ j ∈ S, ∀ x, x ∈ V i → x ∈ V j → i=j)
    (nonempty : owners C O V S ≠ ∅)
    (closed : ∀ i ∈ owners C O V S, ∀ j, j = i ∨ Arc v O j i → j ∈ S ∧ j ≠ p) :
    2 ≤ (S.filter fun j => V j ⊆ C).card ∧
      ((S.filter fun j => V j ⊆ C).card ≤ 2 → t ∈ S → Source v O t →
       ∀ i ∈ owners C O V S, ¬ Home v O p i) := by
  classical
  let L := owners C O V S
  have sub : L ⊆ S.erase p := by
    intro i hi
    obtain ⟨hs,ip⟩ := closed _ hi i (.inl rfl)
    exact mem_erase.mpr ⟨ip,hs⟩
  have size := enough s.paid uniq
  have lt : L.card < (S.erase p).card := by
    by_contra! ge
    have eq := eq_of_subset_of_card_le sub ge
    obtain ⟨i,hi,src⟩ := s.clear L (nonempty_iff_ne_empty.mpr nonempty)
    have source : Source v O i := by
      refine (source_iff i).mpr ?_
      intro j edge
      obtain ⟨hs,jp⟩ := closed _ hi j (.inr edge)
      exact src j (by rw [eq];exact mem_erase.mpr ⟨jp,hs⟩) edge
    exact off s.paid hi (s.source_active source)
  rw [card_erase_of_mem start] at lt
  change S.card ≤ L.card + _ at size
  refine ⟨by omega,?_⟩
  intro small ht source i hi path
  have np : p ≠ t := (distinct s.paid).1
  have nt : t ∉ L := fun h => off s.paid h (by simp)
  have exactL : L = (S.erase p).erase t := by
    apply eq_of_subset_of_card_le
    · intro k hk
      exact mem_erase.mpr ⟨fun e => nt (e ▸ hk),sub hk⟩
    rw [card_erase_of_mem (mem_erase.mpr ⟨np.symm,ht⟩),card_erase_of_mem start]
    omega
  induction path with
  | refl => exact off s.paid hi (by simp)
  | @tail j k rest edge ih =>
    obtain ⟨hs,jp⟩ := closed k hi j (.inr edge)
    have jt : j ≠ t := fun eq => np ((source.no_entry (eq ▸ rest)))
    exact ih (by change j ∈ L; rw [exactL]; exact mem_erase.mpr ⟨jt,mem_erase.mpr ⟨jp,hs⟩⟩)

end Wake
#print axioms Wake.split
end
end EFXNPlusFive.CommonTopMenu

