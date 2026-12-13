import EFXNPlusFive.CommonReachCount
import EFXNPlusFive.CommonTopDrift

/-!
# Retained-pair terminal threshold [822] §§2–4

At a terminal the retained high pair sits in the original home cone,
outside the released source d. A new triple D need not have been paid
at original outside prices. If it is unreached, the *pre-creation*
assignment witnesses its heads and gives a bare source paid at its own
then-current prices. This is enough to make the true threshold h.
-/
namespace EFXNPlusFive.CommonReach
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk Clear)
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C D : Finset G} {O A V : I → Finset G} {h : G}
  {p d m u b i j : I} {rank : I → ℕ} {X : Finset I}

/-- A comparison on original exterior singleton labels, witnessing the
non-atomic head prices *before* a possible triple was installed. -/
structure Prior (v : I → G → ℝ) (C D : Finset G) (h : G) (O : I → Finset G)
    (d : I) (V : I → Finset G) : Prop where
  clear : Settled v O d V
  bare : ∀ i, ¬ Home v O d i → ∀ z, z ∉ C → O i = {z} →
    ∃ j, ¬ Home v O d j ∧ V j = {z}
  cap : ∀ i, ¬ Home v O d i → v i h ≤ value v i (V i)
  paid : ∀ i, ¬ Home v O d i → Heads v i D (value v i (V i))
  back : ∀ i, OuterSource v O d V i → ∀ z, z ∉ C → V i = {z} →
    ∀ k, Home v O d k → v k h ≤ value v k D → v k z ≤ value v k D → False

/-- A terminal with three possible core-only slots: m retained, u
carrying D, and b (possibly the pool position d itself). -/
structure Retained (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p d m : I) (h : G)
    (A : I → Finset G) (D : Finset G) (u b : I) : Prop where
  state : Trial v C rank {p,d,m} O
  high : h ∈ C
  inside : Home v O d m
  home : ∀ i, Home v O d i → i ≠ d → A i = O i
  bank : ∀ i, Home v O d i → Heads v i D (value v i (O i))
  unique : ∀ i j z, z ∈ A i → z ∈ A j → i = j
  seats : ∀ i, i ≠ d → Can v h D A d i i
  no : ∀ τ : Equiv.Perm I, (∀ i, Can v h D A d i (τ i)) → False
  seed : ∃ i, Can v h D A d i d
  middle : A u = D
  core : ∀ j, A j ⊆ C → j = m ∨ j = u ∨ j = b
  history : Early.Guarded v O D ∨ ∃ V, Prior v C D h O d V

namespace Retained
variable (s : Retained v C rank O p d m h A D u b)
include s

theorem low :
    ∀ k, Home v O d k → value v k D < v k h ∧ value v k (A b) < v k h ∧
      value v k (A d) < v k h := by
  obtain ⟨L,r⟩ := create (Can v h D A d) (fun _ => True) d trivial s.seats s.no
  have nn := s.state.nn
  have atom (i : I) := s.state.paid.paid i h s.high
  have occupied (i : I) (hi : i ∈ L) (ne : i ≠ d) : ¬ Home v O d i := by
    intro path
    exact r.excludes (B:=O) nn (fun _ _ => trivial) s.home
      (fun k hk => ⟨atom k,s.bank k hk⟩) path hi ne
  have md : m ≠ d := (CommonTopMenu.distinct s.state.paid).2.2.symm
  have blocked : m ∉ L := fun hm => occupied m hm md s.inside
  have oldstock (j : I) (hj : j ∈ L) (out : ¬ A j ⊆ C) :
      ∃ i z, ¬ Home v O d i ∧ z ∈ A j ∧ z ∉ C ∧ O i = {z} := by
    obtain ⟨z,hz,nc⟩ := not_subset.mp out
    obtain ⟨i,hi⟩ := s.state.paid.outside z nc
    have ni : i ∉ ({p,d,m} : Finset I) :=
      fun yes => nc ((s.state.paid.active _ yes).2 hi)
    obtain ⟨a,_,eq⟩ := s.state.paid.bare i ni
    have id' : i ≠ d := fun e => ni (by simp [e])
    have zi : ¬ Home v O d i := by
      intro path
      have ji := s.unique j i z hz (by rwa [s.home i path id'])
      exact occupied i (ji ▸ hj) id' path
    rw [eq,mem_singleton] at hi
    exact ⟨i,z,zi,hz,nc,by rw [eq,hi]⟩
  have used : ∃ i ∈ L, i ≠ d := by
    obtain ⟨i,pay⟩ := s.seed
    exact ⟨i,r.closed d r.start i trivial pay⟩
  have oldCount (cap : Early.Guarded v O D ∨ u ∈ L) : Two A C L := by
    have cmp : Comparison v h C D A d (fun _ => True) L (fun i => ¬ Home v O d i) O :=
      ⟨nn,r,s.unique,fun _ _ => trivial,occupied,oldstock,fun i _ => atom i,
        cap.imp (fun g i _ => g i) (fun hu => ⟨u,hu,s.middle⟩)⟩
    have clr : Clear (OnSide (fun i => ¬ Home v O d i) (Arc v O)) := by
      intro S hS
      obtain ⟨i,hi,src⟩ := s.state.clear S hS
      exact ⟨i,hi,fun j hj he => src j hj he.2.2⟩
    by_contra small
    obtain ⟨i,zi,src,j,_,z,_,zc,eq⟩ := cmp.bare_source small used clr
    have source : Source v O i := by
      intro l
      by_cases hl : Home v O d l
      · exact le_of_not_gt fun edge => zi (show Walk (Arc v O) d i from
          Relation.ReflTransGen.tail hl edge)
      exact src l hl
    exact zc ((s.state.paid.active i (s.state.source_active source)).2 (by rw [eq];simp))
  have tag (j : I) (hj : j ∈ L) (core : A j ⊆ C) : j = u ∨ j = b :=
    (s.core j core).resolve_left (fun eq => blocked (eq ▸ hj))
  have endpoints (two : Two A C L) : u ∈ L ∧ b ∈ L := by
    obtain ⟨j,hj,k,hk,jk,cj,ck⟩ := two
    rcases tag j hj cj with ju|jb <;> rcases tag k hk ck with ku|kb
    · exact (jk (ju.trans ku.symm)).elim
    · exact ⟨ju ▸ hj,kb ▸ hk⟩
    · exact ⟨ku ▸ hk,jb ▸ hj⟩
    exact (jk (jb.trans kb.symm)).elim
  have reject (k : I) (hk : Home v O d k) (j : I) (hj : j ∈ L)
      (high : v k h ≤ value v k (A j))
      (paid : Heads v k D (value v k (A j)) ∨ u ∈ L) : False := by
    have put := r.pull nn trivial hj high (paid.imp_right fun hu => ⟨u,hu,s.middle⟩)
    exact occupied k put.1 put.2 hk
  intro k hk
  have result : b ∈ L ∧ value v k D < v k h := by
    by_cases reached : u ∈ L
    · refine ⟨(endpoints (oldCount (.inr reached))).2,lt_of_not_ge ?_⟩
      intro high
      exact reject k hk u reached (by rwa [s.middle]) (.inr reached)
    have small : ¬ Two A C L := fun two => reached (endpoints two).1
    obtain prior|⟨V,pre⟩ := s.history
    · exact (small (oldCount (.inl prior))).elim
    have cmp : Comparison v h C D A d (fun _ => True) L (fun i => ¬ Home v O d i) V := by
      refine ⟨nn,r,s.unique,fun _ _ => trivial,occupied,?_,pre.cap,.inl pre.paid⟩
      intro j hj out
      obtain ⟨i,z,zi,hz,zc,eq⟩ := oldstock j hj out
      obtain ⟨l,hl,hold⟩ := pre.bare i zi z zc eq
      exact ⟨l,z,hl,hz,zc,hold⟩
    obtain ⟨j,hj,cj⟩ := cmp.contains_core
    have jb := (tag j hj cj).resolve_left (fun e => reached (e ▸ hj))
    refine ⟨jb ▸ hj,lt_of_not_ge ?_⟩
    intro high
    obtain ⟨i,zi,src,l,hl,z,hz,zc,eq⟩ := cmp.bare_source small used pre.clear
    apply pre.back i ⟨zi,src⟩ z zc eq k hk high
    apply le_of_not_gt
    intro above
    have total := above.le.trans (atom_le nn k hz)
    exact reject k hk l hl (high.trans total) (.inl (heads_of_ge nn total))
  have lowSlot (j : I) (hj : j ∈ L) : value v k (A j) < v k h := by
    apply lt_of_not_ge
    intro high
    exact reject k hk j hj high (.inl (heads_of_ge nn (result.2.le.trans high)))
  exact ⟨result.2,lowSlot b result.1,lowSlot d r.start⟩

end Retained
#print axioms Retained.low
end EFXNPlusFive.CommonReach
