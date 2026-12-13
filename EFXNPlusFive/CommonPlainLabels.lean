import EFXNPlusFive.CommonPlainDouble
import EFXNPlusFive.CommonTopFixedOffer

/-! Locate the labels in the two low sides. Each side carrying an old
strict exterior offer must meet the old a+g mark on the home side. The
original p price ensures that a and b occur on opposite sides. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_separate (ab : O p = {a,b}) (parts : Parts C P Q (O m))
    (lo : value v p P < v p h) (hi : value v p Q < v p h) :
    (a ∈ P ∧ b ∈ Q) ∨ (a ∈ Q ∧ b ∈ P) := by
  have all : O p ⊆ P ∪ Q := by rw [parts.same_left s.plain_base]; exact subset_union_left
  have who : a ∈ P ∨ a ∈ Q := mem_union.mp (all (by rw [ab];simp))
  have other : b ∈ P ∨ b ∈ Q := mem_union.mp (all (by rw [ab];simp))
  have high := s.paid.paid p h s.highest.label
  rcases who with pa|qa <;> rcases other with pb|qb
  · exact (not_lt_of_ge (high.trans (mono_value s.trial.nn p (by rw [ab];simp [insert_subset,pa,pb])))) lo |>.elim
  · exact Or.inl ⟨pa,qb⟩
  · exact Or.inr ⟨qa,pb⟩
  exact (not_lt_of_ge (high.trans (mono_value s.trial.nn p (by rw [ab];simp [insert_subset,qa,qb])))) hi |>.elim

theorem plain_hits (hm : Home v O t m) (ap : a ∈ O p) (mark : Wants v O t {a,g})
    (parts : Parts C P Q (O m)) (seat : PlainSeat v O p t m h z A P) :
    a ∈ P ∨ g ∈ P := by
  obtain ⟨i,out,want⟩ := seat.strict
  have ag : a ≠ g := fun e => s.spare.free p (e ▸ ap)
  by_contra! miss
  exact s.plain_meet hm out want seat.original mark (card_pair ag)
    (s.plain_support parts) (by simp [insert_subset,ap]) (by simp [miss.1,miss.2])

theorem plain_pair_labels (hm : Home v O t m)
    (ab : O p = {a,b}) (mark : Wants v O t {a,g})
    (parts : Parts C P Q (O m)) (size : P.card = 2)
    (seat : PlainSeat v O p t m h z A P) (cheap : value v p Q < v p h) :
    Whole v O {b,g} ∧ ∃ x ∈ O t, P = {a,x} ∧ Q = insert b (insert g ((O t).erase x)) := by
  have ap : a ∈ O p := by rw [ab];simp
  have bp : b ∈ O p := by rw [ab];simp
  have sep := s.plain_separate ab parts (seat.low p (Or.inl rfl)) cheap
  have arm : ∃ c, c ∈ O p ∧ c ∈ P := sep.elim (fun yes => ⟨a,ap,yes.1⟩) (fun yes => ⟨b,bp,yes.2⟩)
  have gp : g ∉ P := by
    intro yes
    obtain ⟨c,cp,cl⟩ := arm
    have cg : c ≠ g := fun e => s.spare.free p (e ▸ cp)
    have eq : P = {c,g} := (eq_of_subset_of_card_le
      (by simp [insert_subset,cl,yes] : ({c,g} : Finset G) ⊆ P) (by rw [size,card_pair cg])).symm
    obtain ⟨j,jo,strict⟩ := seat.strict
    exact not_lt_of_ge (s.plain_no_pg hm cp jo) (by rwa [eq] at strict)
  have here := (s.plain_hits hm ap mark parts seat).resolve_right gp
  have other := (sep.resolve_right (fun wrong => parts.pt a here wrong.1)).2
  have nb := fun hb => parts.pt b hb other
  have support := s.plain_support parts
  have paid := s.plain_bg hm bp seat support nb gp
  obtain ⟨x,ax,eq⟩ := split_pair size here
  have xp : x ∈ P := by rw [eq];simp
  have bx : b ≠ x := fun e => nb (e.symm ▸ xp)
  have gx : g ≠ x := fun e => gp (e.symm ▸ xp)
  have xt : x ∈ O t := by
    have range := support xp
    rw [ab] at range
    simpa [ax.symm,bx.symm,gx.symm] using range
  refine ⟨paid,x,xt,eq,?_⟩
  have ng : g ∈ Q := by
    have mem : g ∈ P ∪ Q := by rw [parts.same_left s.plain_base];simp
    exact (mem_union.mp mem).resolve_left gp
  ext y
  constructor
  · intro yq
    have ya : y ≠ a := fun e => parts.pt a here (e ▸ yq)
    have yx : y ≠ x := fun e => parts.pt x xp (e ▸ yq)
    have range := s.plain_support parts.swap yq
    rw [ab] at range
    simp [ya,yx] at range ⊢; tauto
  intro bin
  rcases mem_insert.mp bin with rfl|tail
  · exact other
  rcases mem_insert.mp tail with rfl|rem
  · exact ng
  have yn : y ∉ P := by
    have ya : y ≠ a := fun e => s.plain_base.pt a ap (mem_insert_of_mem (e ▸ mem_of_mem_erase rem))
    simp [eq,ya,(mem_erase.mp rem).1]
  have mem : y ∈ P ∪ Q := by
    rw [parts.same_left s.plain_base]
    exact mem_union_right _ (mem_insert_of_mem (mem_of_mem_erase rem))
  exact (mem_union.mp mem).resolve_left yn

theorem plain_triple_labels (hm : Home v O t m)
    (ab : O p = {a,b}) (mark : Wants v O t {a,g})
    (parts : Parts C P Q (O m)) (size : P.card = 3)
    (left : PlainSeat v O p t m h z A P) (right : PlainSeat v O p t m h z A Q)
    (aq : a ∈ Q) (bp : b ∈ P) :
    Whole v O {b,g} ∧ ∃ x ∈ O t, P = {b,g,x} ∧ Q = insert a ((O t).erase x) := by
  have ao : a ∈ O p := by rw [ab];simp
  have bo : b ∈ O p := by rw [ab];simp
  have na := fun yes => parts.pt a yes aq
  have gp := (s.plain_hits hm ao mark parts left).resolve_left na
  have bg : b ≠ g := fun e => s.spare.free p (e ▸ bo)
  have paid := s.plain_bg hm bo right (s.plain_support parts.swap) (parts.pt b bp) (parts.pt g gp)
  obtain ⟨x,xp,xb,xg,eq⟩ := third_label size bp gp bg
  rw [pair_comm x g] at eq
  have xa : x ≠ a := fun e => na (e ▸ xp)
  have xt : x ∈ O t := by
    have range := s.plain_support parts xp
    rw [ab] at range
    simpa [xa,xb,xg] using range
  refine ⟨paid,x,xt,eq,?_⟩
  ext y
  constructor
  · intro yq
    have yb : y ≠ b := fun e => parts.pt b bp (e ▸ yq)
    have yg : y ≠ g := fun e => parts.pt g gp (e ▸ yq)
    have yx : y ≠ x := fun e => parts.pt x xp (e ▸ yq)
    have range := s.plain_support parts.swap yq
    rw [ab] at range
    simpa [yb,yg,yx] using range
  intro mem
  rcases mem_insert.mp mem with rfl|rem
  · exact aq
  have yt := mem_of_mem_erase rem
  have yb : y ≠ b := fun e => s.plain_base.pt b bo (mem_insert_of_mem (e ▸ yt))
  have yg : y ≠ g := fun e => s.spare.free t (e ▸ yt)
  have yn : y ∉ P := by simp [eq,yb,yg,(mem_erase.mp rem).1]
  have all : y ∈ P ∪ Q := by
    rw [parts.same_left s.plain_base]
    exact mem_union_right _ (mem_insert_of_mem yt)
  exact (mem_union.mp all).resolve_left yn

end TwoLow
end EFXNPlusFive.CommonTopMenu
