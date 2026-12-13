import EFXNPlusFive.OneSideMixedBoard

/-!
# Pricing the centre as a single ticket with a chosen physical pad

The virtual tags h and k do not occur as pure labels. The tag h
stands for the funded low pair P, and k for k plus the receiving
row's favourite remaining U pad. Each use below decodes the tags into
the actual disjoint packets before applying the capped-price test.
-/
namespace EFXNPlusFive.OneSide.Scene
open Finset Matching PaidFour TwoTops Early

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {s : Scene I G} {i a j : I} {g : G} {c : I → G}

structure Offer (s : Scene I G) where
  P : Finset G
  m : I
  r : G
  row : m ∈ s.M
  low : P ⊆ s.L
  pair : FundedPair s.v s.C m P
  pad : r ∈ s.U
  apart : Disjoint (s.U.erase r) P

theorem offer (s : Scene I G) : Nonempty (Offer s) := by
  obtain ⟨m,hm,P,hl,hp⟩ := s.witness
  obtain ⟨r,hr,_,ha⟩ := s.split_pair hm hl hp
  exact ⟨P,m,r,hm,hl,hp,hr,ha⟩

namespace Offer
variable (o : Offer s)

theorem excellent (i : I) : ∃ d ∈ s.U.erase o.r, ∀ z ∈ s.U.erase o.r,
    value s.v i {s.k,z} ≤ value s.v i {s.k,d} := by
  apply exists_max_image _ (fun z => value s.v i {s.k,z})
  apply card_pos.mp; rw [card_erase_of_mem o.pad,s.data.right.1]; decide

noncomputable def fav (i : I) := (o.excellent i).choose

theorem good (i : I) : o.fav i ∈ s.U.erase o.r := (o.excellent i).choose_spec.1

noncomputable def u (i : I) (g : G) :=
  if g = s.k then value s.v i {s.k,o.fav i}
  else if g = s.h then value s.v i o.P else s.v i g

noncomputable def N (i : I) : Finset G :=
  univ.filter fun g => s.retain i ≤ o.u i g

theorem allowed : g ∈ o.N i ↔ s.retain i ≤ o.u i g := by simp [N]
theorem kprice (i : I) : o.u i s.k = value s.v i {s.k,o.fav i} := ite_eq_left rfl
theorem hprice (i : I) : o.u i s.h = value s.v i o.P := by simp [u,s.zones.diff]
theorem pure (hg : g ∈ s.B) (i : I) : o.u i g = s.v i g := by
  have hk : g ≠ s.k := fun e => s.Bpure hg (e.symm ▸ s.kmem)
  have hh : g ≠ s.h := fun e => s.Bpure hg (e.symm ▸ s.hmem)
  simp [u,hk,hh]

theorem pure_iff (hg : g ∈ s.B) : g ∈ o.N i ↔ g ∈ s.E i := by
  rw [o.allowed,o.pure hg,E,mem_raised]
  exact ⟨fun h => ⟨mem_eligible.mpr ⟨s.Bpure hg,fun _ ha =>
    (s.pays _ _ ha).trans h⟩,h⟩,And.right⟩

theorem pure_seats (hi : i ∈ s.M) : Seats o.N (s.M.erase i) s.B := by
  obtain ⟨d,hinj,he,him⟩ := s.right hi
  refine ⟨d,hinj,?_,him⟩
  intro j
  have h : d j ∈ s.B := by rw [← him]; exact mem_image_of_mem _ (mem_attach _ _)
  exact (o.pure_iff h).mpr (he j)

theorem insert_ticket (hi : i ∈ s.M) (hg : g ∈ o.N i) (hn : g ∉ s.B) :
    Seats o.N s.M (insert g s.B) := by
  have hs : Seats o.N {i} {g} := by
    refine ⟨fun _ => g,fun j l _ => Subtype.ext ?_,?_,?_⟩
    · exact (mem_singleton.mp j.2).trans (mem_singleton.mp l.2).symm
    · intro j; rw [mem_singleton.mp j.2]; exact hg
    · ext x
      constructor
      · intro h'
        obtain ⟨j,_,rfl⟩ := mem_image.mp h'
        exact mem_singleton_self _
      · intro h'
        exact mem_image.mpr ⟨⟨i,mem_singleton_self _⟩,mem_attach _ _,(mem_singleton.mp h').symm⟩
  have z := join_seats hs (o.pure_seats hi)
    (disjoint_singleton_left.mpr (notMem_erase _ _)) (disjoint_singleton_left.mpr hn)
  rwa [singleton_union,insert_erase hi,singleton_union] at z

theorem h_seats : Seats o.N s.M (insert s.h s.B) := by
  apply o.insert_ticket o.row _ (fun h => s.Bpure h s.hmem)
  rw [o.allowed,o.hprice,s.inside (s.MZ o.row)]
  exact o.pair.pays _ (s.top.mem _)

theorem k_seats : Seats o.N s.M (insert s.k s.B) := by
  obtain ⟨i,hi,hk⟩ := s.kRow
  apply o.insert_ticket hi _ (fun h => s.Bpure h s.kmem)
  rw [o.allowed,o.kprice,s.inside (s.MZ hi)]
  exact (s.kpair hk (s.UL (mem_of_mem_erase (o.good i)))).pays _ (s.top.mem _)

theorem best :
    ∃ c, Board o.N s.M (insert s.k s.B) c ∧ Quartet.Clear (Board.Step o.u s.M c) := by
  apply Board.best s.k o.k_seats o.u
  intro i _ x hx y h
  exact o.allowed.mpr ((o.allowed.mp hx).trans h)

theorem protected_export (hg : g ∈ s.B)
    (w : Seats o.N s.M (insert s.h (insert s.k (s.B.erase g))))
    (i : I) (hi : i ∉ s.M) : s.v i g ≤ s.retain i := by
  obtain ⟨d,b⟩ := Board.obtain_of_seats s.h w
  obtain ⟨m,hm,eh⟩ := b.get (mem_insert_self _ _)
  obtain ⟨n,hn,ek⟩ := b.get (mem_insert_of_mem (mem_insert_self _ _))
  have hmn : m ≠ n := fun e => s.zones.diff (eh.symm.trans ((congrArg d e).trans ek))
  have hP := o.allowed.mp (b.edge _ hm)
  rw [eh,o.hprice] at hP
  have hD := o.allowed.mp (b.edge _ hn)
  rw [ek,o.kprice] at hD
  have hu := mem_of_mem_erase (o.good n)
  have hpe : FundedPair s.v s.C m o.P := ⟨o.pair.two,o.pair.inside,
    fun _ ha => (s.pays _ _ ha).trans hP⟩
  have hde : FundedPair s.v s.C n {s.k,o.fav n} := ⟨card_pair (s.kne (s.UL hu)),
    insert_subset s.kmem (singleton_subset_iff.mpr (s.LC (s.UL hu))),
    fun _ ha => (s.pays _ _ ha).trans hD⟩
  apply s.safe hg hm hn hmn _ hpe o.low hu (disjoint_left.mp o.apart (o.good n)) hde i hi
  have eq (j : I) (hj : j ∈ s.M) : j ∈ s.M \ {m,n} ↔ d j ∈ s.B.erase g := by
    simp only [mem_sdiff,mem_insert,mem_singleton,hj,true_and,not_or]
    constructor
    · rintro ⟨hjm,hjn⟩
      exact (mem_insert.mp ((mem_insert.mp (b.mem hj)).resolve_left
        (fun e => hjm (b.inj hj hm (e.trans eh.symm))))).resolve_left
          (fun e => hjn (b.inj hj hn (e.trans ek.symm)))
    · intro hh
      have hnc := s.Bpure (mem_of_mem_erase hh)
      exact ⟨fun e => hnc (by rw [e,eh]; exact s.hmem),
        fun e => hnc (by rw [e,ek]; exact s.kmem)⟩
  apply b.sub sdiff_subset ((subset_insert _ _).trans (subset_insert _ _)) eq
  intro j hj
  have hmj := (mem_sdiff.mp hj).1
  exact (o.pure_iff (mem_of_mem_erase ((eq _ hmj).mp hj))).mp (b.edge _ hmj)

noncomputable def charge (c : I → G) (i : I) := if i ∈ s.M then o.u i (c i) else s.retain i

theorem inner (hi : i ∈ s.M) : o.charge c i = o.u i (c i) := ite_eq_left hi
theorem outer (hi : i ∉ s.M) : o.charge c i = s.retain i := ite_eq_right hi

theorem patch (b : Board o.N s.M (insert s.k s.B) c) (ha : a ∈ s.M) (he : c a = s.k) :
    Patch s a (o.fav a) (o.charge c) := by
  have hm (i : I) : s.retain i ≤ o.charge c i := by
    by_cases hi : i ∈ s.M
    · rw [o.inner hi]; exact o.allowed.mp (b.edge _ hi)
    rw [o.outer hi]
  refine ⟨ha,hm,fun _ hi => o.outer hi,by rw [o.inner ha,he,o.kprice],?_⟩
  have eq (j) (hj : j ∈ s.M) : j ∈ s.M.erase a ↔ c j ∈ s.B := by
    rw [mem_erase,and_iff_left hj]
    exact ⟨fun h => (mem_insert.mp (b.mem hj)).resolve_left
      (fun e => h (b.inj hj ha (e.trans he.symm))),fun h e => s.Bpure h (by rw [e,he]; exact s.kmem)⟩
  apply b.sub (erase_subset _ _) (subset_insert _ _) eq
  intro j hj
  have hmj := mem_of_mem_erase hj
  have hg := (eq j hmj).mp hj
  exact mem_raised.mpr ⟨(mem_raised.mp ((o.pure_iff hg).mp (b.edge j hmj))).1,
    by rw [o.inner hmj,o.pure hg]⟩

#print axioms best
#print axioms protected_export
#print axioms patch
end Offer
end EFXNPlusFive.OneSide.Scene
