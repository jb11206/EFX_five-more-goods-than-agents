import EFXNPlusFive.ProtectedBare
import EFXNPlusFive.ProtectedThree

/-! Exterior coverage within a protected paid inventory. No bare-origin
access is presumed; the barrier is proved from eligibility and the
proved physical append at the reserve. -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous
open Finset PaidFour Quartet
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P D : Finset I} {B : I → Finset G}
  {h c d x y : G} {ρ i j r t : I} {p : I → ℕ}


variable {a b u : I} {q z : G} {R T : Finset G}


/-- A protected outside singleton cannot be a successor of any D row. -/
theorem Protected.wall (ep : Protected v C D h ρ P B) (id : i ∈ D)
    (jd : j ∉ D) (jp : j ∉ P) : value v i (B j) < value v i (B i) := by
  obtain ⟨z,_,jz⟩ := ep.bare j jp
  have zmem : z ∈ (univ \ (D ∪ P)).biUnion B := by
    refine mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simp [jd,jp]
    · rw [jz]; exact mem_singleton_self _
  rw [jz,v_one]
  exact (ep.ceiling z zmem i id).trans_le (ep.paid i h ep.top.1)

/-- Every outside row is reached from one of the outside paired positions,
using only bare successors. That starting pair need not itself be a source. -/
theorem Protected.bare_reach (ep : Protected v C D h ρ P B) (s : Deck v C h ρ B c d)
    (nn : ∀ i g, 0 ≤ v i g) (clr : Clear (Edge v ρ B))
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (td : t ∉ D) :
    ∃ a ∈ P \ D, Walk (fun i j => i ∉ D ∧ j ∉ D ∧ j ∉ P ∧ Edge v ρ B i j) a t := by
  let E (i j : I) := j ∉ P ∧ Edge v ρ B i j
  have sub : Clear E := by
    intro S hs
    obtain ⟨a,ha,n⟩ := clr S hs
    exact ⟨a,ha,fun j hj e => n j hj e.2⟩
  obtain ⟨a,src,path⟩ := source_path sub t
  have od : a ∉ D := by
    induction path with
    | refl => exact td
    | @tail i j _ e ih =>
      exact ih fun id => (ep.wall id td e.1).not_ge e.2.2.2.le
  have an : a ≠ ρ := fun e => od (e.symm ▸ ep.inside)
  have ap : a ∈ P := by
    by_contra ap
    obtain ⟨q,_,ea⟩ := ep.bare a ap
    have src' : Source v ρ B a := fun i hi => src i ⟨ap,hi⟩
    have qout : q ∈ (univ \ (D ∪ P)).biUnion B := by
      refine mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simp [od,ap]
      · rw [ea]; exact mem_singleton_self _
    have over := ep.ceiling q qout ρ ep.inside
    have under := s.expensive nn clr no an src' ea
    exact (over.trans_le (in_packet nn ρ (R:={h,d}) (by simp))).not_ge under.le
  refine ⟨a,mem_sdiff.mpr ⟨ap,od⟩,?_⟩
  induction path with
  | refl => exact .refl
  | @tail i j _ e ih =>
    have id : i ∉ D := fun id => (ep.wall id td e.1).not_ge e.2.2.2.le
    exact (ih id).tail ⟨id,td,e⟩

theorem Protected.reach (ep : Protected v C D h ρ P B) (s : Deck v C h ρ B c d)
    (nn : ∀ i g, 0 ≤ v i g) (clr : Clear (Edge v ρ B))
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (td : t ∉ D) :
    ∃ a ∈ P \ D, Walk (Edge v ρ B) a t := by
  obtain ⟨a,ha,path⟩ := ep.bare_reach s nn clr no td
  refine ⟨a,ha,?_⟩
  exact Relation.ReflTransGen.mono
    (r:=fun i j => i ∉ D ∧ j ∉ D ∧ j ∉ P ∧ Edge v ρ B i j)
    (p:=Edge v ρ B) (fun _ _ e => e.2.2.2) a t path

theorem Protected.crossing (ep : Protected v C D h ρ P B) (id : i ∈ D)
    (td : t ∉ D) (path : Walk (Edge v ρ B) i t) :
    ∃ b ∈ P \ D, ¬Source v ρ B b ∧ Walk (Edge v ρ B) i b ∧ Walk (Edge v ρ B) b t := by
  induction path with
  | refl => exact (td id).elim
  | @tail j k p e ih =>
    by_cases jd : j ∈ D
    · have kp : k ∈ P := by
        by_contra np
        exact (ep.wall jd td np).not_ge e.2.2.le
      exact ⟨k,mem_sdiff.mpr ⟨kp,td⟩,fun src => src _ e,p.tail e,.refl⟩
    obtain ⟨b,hb,ns,ib,bj⟩ := ih jd
    exact ⟨b,hb,ns,ib,bj.tail e⟩

theorem Protected.sealed (ep : Protected v C D h ρ P B)
    (src : ∀ b ∈ P \ D, Source v ρ B b) (id : i ∈ D)
    (td : t ∉ D) : ¬Walk (Edge v ρ B) i t := by
  intro path
  obtain ⟨b,hb,ns,_⟩ := ep.crossing id td path
  exact ns (src b hb)

theorem Protected.pair (ep : Protected v C D h ρ P B) (ip : i ∈ P \ D) :
    i ≠ ρ ∧ (B i).card = 2 ∧ ¬Top v C i h := by
  obtain ⟨pi,id⟩ := mem_sdiff.mp ip
  have ir : i ≠ ρ := fun e => id (e.symm ▸ ep.inside)
  exact ⟨ir,ep.pairs _ pi ir,ep.low i ip⟩

theorem Protected.exterior (ep : Protected v C D h ρ P B) (ip : i ∈ P \ D)
    (jp : j ∈ P \ D) (ij : i ≠ j) : P \ D = {i,j} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset ip (singleton_subset_iff.mpr jp))
    (by rw [ep.dout,card_pair ij])

theorem Protected.interior (ep : Protected v C D h ρ P B) :
    ∃ a ∈ P ∩ D, a ≠ ρ ∧ (B a).card = 2 ∧ Top v C a h ∧ P ∩ D = {ρ,a} := by
  have rp : ρ ∈ P ∩ D := mem_inter.mpr ⟨ep.owner,ep.inside⟩
  have one : ((P ∩ D).erase ρ).card = 1 := by rw [card_erase_of_mem rp,ep.din]
  obtain ⟨a,ae⟩ := card_eq_one.mp one
  have mem : a ∈ (P ∩ D).erase ρ := by rw [ae]; exact mem_singleton_self _
  obtain ⟨ar,ap⟩ := mem_erase.mp mem
  refine ⟨a,ap,ar,ep.pairs _ (mem_inter.mp ap).1 ar,ep.cut.common _ (mem_inter.mp ap).2,?_⟩
  rw [← ae,insert_erase rp]

theorem Protected.outside_of_low (ep : Protected v C D h ρ P B)
    (low : ¬Top v C i h) : i ∉ D :=
  fun id => low (ep.cut.common _ id)

theorem Protected.inside_of_high (ep : Protected v C D h ρ P B)
    (ip : i ∈ P) (high : Top v C i h) : i ∈ D := by
  by_contra nd
  exact ep.low i (mem_sdiff.mpr ⟨ip,nd⟩) high

theorem Protected.no_bare_origin (ep : Protected v C D h ρ P B)
    (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clr : Clear (Edge v ρ B)) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (src : ∀ b ∈ P \ D, Source v ρ B b)
    (bare : i ∉ P) (so : Source v ρ B i) (td : t ∉ D) :
    ¬ Walk (Edge v ρ B) i t := by
  intro path
  have id : i ∉ D := fun hd => ep.sealed src hd td path
  obtain ⟨a,ha,ai⟩ := ep.reach s nn clr no id
  cases ai with
  | refl => exact bare (mem_sdiff.mp ha).1
  | tail _ e => exact so _ e

theorem source_endpoint {E : I → I → Prop} (src : ∀ j, ¬E j t) (path : Walk E a t) :
    a = t := by
  cases path with
  | refl => rfl
  | tail _ e => exact (src _ e).elim

/-- If a D row reaches an exterior endpoint and another outside paired row
is a source, the second outside pair is not a source and lies on a route
to that endpoint. -/
theorem Protected.cross_second (ep : Protected v C D h ρ P B)
    (ad : a ∈ D) (bp : b ∈ P \ D) (bs : Source v ρ B b)
    (td : t ∉ D) (path : Walk (Edge v ρ B) a t) :
    ∃ n ∈ P \ D, n ≠ b ∧ ¬Source v ρ B n ∧ P \ D = {b,n} ∧
      Walk (Edge v ρ B) a n ∧ Walk (Edge v ρ B) n t := by
  obtain ⟨n,np,ns,an,nt⟩ := ep.crossing ad td path
  have nb : n ≠ b := fun e => ns (e.symm ▸ bs)
  exact ⟨n,np,nb,ns,ep.exterior bp np nb.symm,an,nt⟩

/-- At such a crossing, an arbitrary exterior buyer is reached by one of
the two stated rows a and b. No assumption about other bare buyers. -/
theorem Protected.cross_reach (ep : Protected v C D h ρ P B)
    (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clr : Clear (Edge v ρ B)) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (ad : a ∈ D) (bp : b ∈ P \ D) (bs : Source v ρ B b)
    (td : t ∉ D) (path : Walk (Edge v ρ B) a t) (ud : u ∉ D) :
    Walk (Edge v ρ B) a u ∨ Walk (Edge v ρ B) b u := by
  obtain ⟨n,_,_,_,eq,an,_⟩ := ep.cross_second ad bp bs td path
  obtain ⟨z,hz,zu⟩ := ep.reach s nn clr no ud
  rw [eq,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact Or.inr zu
  · exact Or.inl (an.trans zu)

theorem Protected.both_reach (ep : Protected v C D h ρ P B)
    (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clr : Clear (Edge v ρ B)) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (ap : a ∈ P \ D) (bp : b ∈ P \ D) (ab : a ≠ b) (td : t ∉ D) :
    Walk (Edge v ρ B) a t ∨ Walk (Edge v ρ B) b t := by
  obtain ⟨z,hz,zt⟩ := ep.reach s nn clr no td
  rw [ep.exterior ap bp ab,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact Or.inl zt
  · exact Or.inr zt

end
#print axioms Protected.bare_reach
#print axioms Protected.sealed
#print axioms Protected.cross_reach
#print axioms Protected.no_bare_origin
end EFXNPlusFive.Homogeneous

