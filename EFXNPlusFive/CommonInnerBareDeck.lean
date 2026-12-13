import EFXNPlusFive.CommonInnerSeed

/-! Convert the two actually retained exterior tickets of a bare
release to the one-ticket projection. Replacing the other ticket by
z+b returns z to the side exactly once and uses a genuinely unused
pad distinct from the retained ticket. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O W V : I → Finset G} {C D Q : Finset G}
  {t d u : I} {h z b : G}

structure BareDeck (v : I → G → ℝ) (O W V : I → Finset G) (t d u : I)
    (C D Q : Finset G) (h z : G) : Prop where
  dry : ¬ Home v O t d
  wet : ¬ Home v O t u
  sep : d ≠ u
  left : W u = D
  right : W d = Q
  dc : D ⊆ C
  qc : Q ⊆ C
  dis : Disjoint D Q
  zc : z ∉ C
  oz : z ∈ outerStock v O t
  stock : SideInventory (fun i => ¬ Home v O t i) W
    (((outerStock v O t \ C).erase z) ∪ D ∪ Q)
  bare : ∀ i, ¬ Home v O t i → i ≠ d → i ≠ u →
    ∃ x, x ∉ C ∧ x ≠ z ∧ W i = {x}
  seats : ∀ i, ¬ Home v O t i → v i h ≤ value v i (W i) ∧
    v i z ≤ value v i (W i) ∧ Heads v i D (value v i (W i))
  home : Still v O t W
  prior : ProjectionPrior v C D h O t V

namespace BareDeck
variable (s : BareDeck v O W V t d u C D Q h z)
include s

theorem drop_other {rank : I → ℕ} {P : Finset I} (base : Trial v C rank P O)
    (hc : h ∈ C) (bc : b ∈ C) (bd : b ∉ D) (bh : ∀ i, v i b ≤ v i h)
    (low : ∀ i, Home v O t i → v i z ≤ v i h ∧ value v i D ≤ v i h) :
    ∃ A, ExteriorSeed v O A V t d u C D ((outerStock v O t \ C) ∪ D ∪ {b}) h z b := by
  classical
  let Z := outerStock v O t \ C
  let B := swapIn W d {z,b}
  have zZ : z ∈ Z := mem_sdiff.mpr ⟨s.oz,s.zc⟩
  have trim : ((Z.erase z) ∪ D ∪ Q) \ W d = Z.erase z ∪ D := by
    rw [s.right]
    ext x
    simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨mem|q,nq⟩
      · exact mem
      exact (nq q).elim
    intro mem
    refine ⟨Or.inl mem,?_⟩
    intro q
    rcases mem with hz|d
    · exact (mem_sdiff.mp (mem_of_mem_erase hz)).2 (s.qc q)
    exact disjoint_left.mp s.dis d q
  have fresh : Disjoint ({z,b} : Finset G) (((Z.erase z) ∪ D ∪ Q) \ W d) := by
    rw [trim]
    apply disjoint_left.mpr
    intro x packet consumed
    rcases mem_insert.mp packet with rfl|eq
    · rcases mem_union.mp consumed with old|h
      · exact (mem_erase.mp old).1 rfl
      exact s.zc (s.dc h)
    rw [mem_singleton.mp eq] at consumed
    rcases mem_union.mp consumed with old|h
    · exact (mem_sdiff.mp (mem_of_mem_erase old)).2 bc
    exact bd h
  have expand : (Z.erase z ∪ D) ∪ {z,b} = (Z ∪ D) ∪ {b} := by
    ext x; simp only [mem_union,mem_erase,mem_insert,mem_singleton]
    constructor
    · rintro ((⟨_,xZ⟩|xD)|eq|eq)
      · exact Or.inl (Or.inl xZ)
      · exact Or.inl (Or.inr xD)
      · exact Or.inl (Or.inl (eq.symm ▸ zZ))
      exact Or.inr eq
    rintro ((inside|part)|pad)
    · by_cases eq : x = z
      · exact Or.inr (Or.inl eq)
      exact Or.inl (Or.inl ⟨eq,inside⟩)
    · exact Or.inl (Or.inr part)
    exact Or.inr (Or.inr pad)
  have inv : SideInventory (fun i => ¬ Home v O t i) B (Z ∪ D ∪ {b}) := by
    have fresh := s.stock.replace s.dry fresh
    change SideInventory (fun i => ¬ Home v O t i) B
      ((((Z.erase z) ∪ D ∪ Q) \ W d) ∪ {z,b}) at fresh
    rwa [trim,expand] at fresh
  refine ⟨B,ExteriorSeed.of_projection_stock base hc bc s.zc bh s.dc s.oz s.wet s.dry s.sep
    s.prior inv inv.unique (by change swapIn W d {z,b} u = D; rw [swapIn_off _ s.sep.symm,s.left])
    (by simp [B]) ?_ ?_⟩
  · intro i outside ne1 ne2
    obtain ⟨x,xc,ne,rece⟩ := s.bare i outside ne1 ne2
    exact ⟨x,by simp [ne,xc],by change swapIn W d {z,b} i = {x}; rw [swapIn_off _ ne1,rece]⟩
  intro i id'
  rw [show B i = W i from swapIn_off _ id']
  by_cases home : Home v O t i
  · rw [s.home i home]
    have cap := base.paid.paid i h hc
    obtain ⟨zl,dl⟩ := low i home
    exact ⟨cap,zl.trans cap,heads_of_ge base.nn (dl.trans cap)⟩
  exact s.seats i home

end BareDeck
#print axioms BareDeck.drop_other
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O W V V' : I → Finset G} {C D Q K : Finset G}
  {p t d u m k : I} {h z c y : G} {rank : I → ℕ}

theorem BareDeck.reject (s : BareDeck v O W V t d u C D Q h z)
    (base : Trial v C rank {p,t,m} O) (pout : ¬ Home v O t p)
    (hm : Home v O t m) (eight : C.card = 8) (hc : h ∈ C)
    (ks : K ⊆ C) (sep : Disjoint D K) (hd : h ∉ D) (hk : h ∉ K)
    (sz : D.card = 2 ∨ D.card = 3) (kp : K.card = 2)
    (top : ∀ i x, x ∈ C → v i x ≤ v i h)
    (low : ∀ i, Home v O t i → v i z ≤ v i h ∧ value v i D ≤ v i h)
    (ki : Home v O t k) :
    value v k K < v k h := by
  apply inner_no_high_projected base pout hm eight hc s.dc ks sep hd hk sz kp top low ?_ ki
  intro b bc bd
  obtain ⟨A,s'⟩ := s.drop_other base hc bc bd (fun i => top i b bc) low
  exact ⟨A,V,d,u,s'⟩

/-- Use whichever genuine retained ticket does not contain c. Neither
one contains y, so holding out the physical mixed pair {c,y} cannot
cross the chosen ticket's label stock. -/
theorem mixed_pair_of_bare_stop (first : BareDeck v O W V t d u C D Q h z)
    (second : BareDeck v O W V' t u d C Q D h z)
    (base : Trial v C rank {p,t,m} O) (pout : ¬ Home v O t p)
    (hm : Home v O t m) (eight : C.card = 8) (hc : h ∈ C)
    (cc : c ∈ C) (yc : y ∈ C) (cy : c ≠ y) (ch : h ≠ c) (yh : h ≠ y)
    (hd : h ∉ D) (hq : h ∉ Q) (dy : y ∉ D) (qy : y ∉ Q)
    (dsz : D.card = 2 ∨ D.card = 3) (qsz : Q.card = 2 ∨ Q.card = 3)
    (top : ∀ i x, x ∈ C → v i x ≤ v i h)
    (low : ∀ i, Home v O t i → v i z ≤ v i h ∧
      value v i D ≤ v i h ∧ value v i Q ≤ v i h)
    (ki : Home v O t k) : value v k {c,y} < v k h := by
  have sub : ({c,y} : Finset G) ⊆ C := by simp [insert_subset,cc,yc]
  have nk : h ∉ ({c,y} : Finset G) := by simp [ch,yh]
  have size : ({c,y} : Finset G).card = 2 := card_pair cy
  by_cases cd : c ∈ D
  · have cq : c ∉ Q := fun cQ => disjoint_left.mp first.dis cd cQ
    have sep : Disjoint Q ({c,y} : Finset G) := by
      refine disjoint_left.mpr ?_
      intro x xx hx
      rcases mem_insert.mp hx with rfl|eq
      · exact cq xx
      exact qy ((mem_singleton.mp eq) ▸ xx)
    exact second.reject base pout hm eight hc sub sep hq nk qsz size top
      (fun i hi => ⟨(low i hi).1,(low i hi).2.2⟩) ki
  have sep : Disjoint D ({c,y} : Finset G) := by
    refine disjoint_left.mpr ?_
    intro x xx hx
    rcases mem_insert.mp hx with rfl|eq
    · exact cd xx
    exact dy ((mem_singleton.mp eq) ▸ xx)
  exact first.reject base pout hm eight hc sub sep hd nk dsz size top
    (fun i hi => ⟨(low i hi).1,(low i hi).2.1⟩) ki

#print axioms BareDeck.reject
#print axioms mixed_pair_of_bare_stop
end EFXNPlusFive.CommonTopMenu
