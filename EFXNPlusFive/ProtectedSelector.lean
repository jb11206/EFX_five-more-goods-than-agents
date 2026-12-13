import EFXNPlusFive.HomogeneousRemount

/-!
# Reserved active good: actual labelled inventory and the high-first selector

The two spare identities are quantified separately at each candidate.
An improvement may change both spares and the three paired positions,
but must leave every physical outside label singly held and pay every
active atom at the *same* nine-good floor.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous
open Finset PaidFour Quartet
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P D : Finset I} {B : I → Finset G}
  {h c d x y : G} {ρ i j r t : I} {p : I → ℕ}

def Packet (C T : Finset G) : Prop :=
  (∃ q, q ∉ C ∧ T = {q}) ∨ T.card = 2 ∧ T ⊆ C

structure Deck (v : I → G → ℝ) (C : Finset G) (h : G)
    (ρ : I) (B : I → Finset G) (c d : G) : Prop where
  peak : Top v C ρ h
  fix : B ρ = {h}
  pc : c ∈ C
  pd : d ∈ C
  cd : c ≠ d
  paid : ∀ i g, g ∈ C → v i g ≤ value v i (B i)
  stock : ∀ x, count B x + bit c x + bit d x = 1
  form : ∀ i, i ≠ ρ → Packet C (B i)

structure Priority (v : I → G → ℝ) (C : Finset G) (h : G) (p : I → ℕ) : Prop where
  inj : Function.Injective p
  high : ∀ i j, Top v C i h → ¬Top v C j h → p i < p j

def Optimal (v : I → G → ℝ) (C : Finset G) (h : G)
    (ρ : I) (B : I → Finset G) (p : I → ℕ) : Prop :=
  ∀ A e f, Deck v C h ρ A e f → ∀ i,
    (∀ j, p j < p i → value v j (B j) ≤ value v j (A j)) →
    value v i (A i) ≤ value v i (B i)

theorem Deck.flip (s : Deck v C h ρ B c d) : Deck v C h ρ B d c :=
  ⟨s.peak,s.fix,s.pd,s.pc,s.cd.symm,s.paid,fun x => by have := s.stock x; omega,s.form⟩

theorem Deck.free (s : Deck v C h ρ B c d) (i : I) : c ∉ B i := by
  intro hm
  have hm' : mark (B i) c = 1 := ite_eq_left hm
  have := s.stock c
  have := own_le B i c
  have : bit c c = 1 := by simp [bit]
  omega

theorem Deck.ch (s : Deck v C h ρ B c d) : c ≠ h := by
  intro he
  exact s.free ρ (by rw [s.fix,he]; exact mem_singleton_self _)

theorem Deck.distinct (s : Deck v C h ρ B c d) (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
  apply unique_of_count _ hi hj
  have := s.stock x
  omega

theorem Deck.away (s : Deck v C h ρ B c d) (ne : i ≠ ρ) : h ∉ B i :=
  fun hi => ne (s.distinct hi (by rw [s.fix]; exact mem_singleton_self _))

theorem Deck.no_cross (s : Deck v C h ρ B c d) (ne : i ≠ j)
    (hi : x ∈ B i) (hj : y ∈ B j) : x ≠ y :=
  fun eq => ne (s.distinct hi (eq.symm ▸ hj))

theorem Deck.cover (s : Deck v C h ρ B c d) (xc : x ≠ c) (xd : x ≠ d) :
    ∃ i, x ∈ B i := by
  by_contra! hh
  have := s.stock x
  simp [count,mark,bit,xc,xd,hh] at this

theorem Reserve.deck (s : Reserve v C h ρ P B) (hc : C.card = 9) :
    ∃ c d, Deck v C h ρ B c d := by
  have sub : P.biUnion B ⊆ C :=
    biUnion_subset_iff_forall_subset.mpr fun i hi => (s.active _ hi).2
  have card : (P.biUnion B).card = 7 := by
    rw [card_biUnion (s.distinct _),← sum_erase_add _ _ s.owner]
    have hu (i : I) (hi : i ∈ P.erase ρ) : (B i).card = 2 :=
      s.pairs _ (mem_erase.mp hi).2 (mem_erase.mp hi).1
    rw [sum_eq_card_nsmul hu,card_erase_of_mem s.owner,s.four,s.held,card_singleton]
    rfl
  have two : (C \ P.biUnion B).card = 2 := by rw [card_sdiff_of_subset sub,hc,card]
  obtain ⟨c,d,cd,eq⟩ := card_eq_two.mp two
  have free (x : G) (hx : x = c ∨ x = d) : x ∈ C ∧ ∀ i, x ∉ B i := by
    have hx' : x ∈ C \ P.biUnion B := by rw [eq,mem_insert,mem_singleton]; exact hx
    obtain ⟨xc,xn⟩ := mem_sdiff.mp hx'
    refine ⟨xc,fun i hi => ?_⟩
    by_cases ip : i ∈ P
    · exact xn (mem_biUnion.mpr ⟨i,ip,hi⟩)
    · exact (mem_eligible.mp (s.single ip hi)).1 xc
  obtain ⟨cc,cf⟩ := free c (.inl rfl)
  obtain ⟨dc,df⟩ := free d (.inr rfl)
  refine ⟨c,d,s.top,s.held,cc,dc,cd,s.paid,?_,?_⟩
  · intro x
    by_cases xc : x = c
    · subst x; simp [bit,count,mark,cf,cd]
    by_cases xd : x = d
    · subst x; simp [bit,count,mark,df,xc]
    have owns : ∃ i, x ∈ B i := by
      by_cases nx : x ∈ C
      · have yu : x ∈ P.biUnion B := by
          by_contra hno
          have hm := mem_sdiff.mpr ⟨nx,hno⟩
          rw [eq,mem_insert,mem_singleton] at hm
          exact (hm.resolve_left xc) |> xd
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp yu
        exact ⟨i,hi⟩
      · exact s.outside _ nx
    obtain ⟨i,hi⟩ := owns
    unfold count
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [mark,bit,hi,xc,xd]
    · intro j _ ne
      have hj : x ∉ B j := fun hj => ne (s.unique _ _ _ hj hi)
      simp [mark,hj]
  · intro i ir
    by_cases ip : i ∈ P
    · exact Or.inr ⟨s.pairs _ ip ir,(s.active _ ip).2⟩
    · exact Or.inl (s.bare i ip)

def chargedRows (C : Finset G) (B : I → Finset G) := by
  classical
  exact univ.filter fun i => B i ⊆ C

@[simp] theorem mem_chargedRows : i ∈ chargedRows C B ↔ B i ⊆ C := by
  classical
  simp [chargedRows]

theorem Deck.reserve (s : Deck v C h ρ B c d) (hc : C.card = 9) :
    Reserve v C h ρ (chargedRows C B) B := by
  let P := chargedRows C B
  have rp : ρ ∈ P := mem_chargedRows.mpr (by rw [s.fix]; exact singleton_subset_iff.mpr s.peak.1)
  have pair (i : I) (ip : i ∈ P) (ir : i ≠ ρ) : (B i).card = 2 := by
    rcases s.form _ ir with ⟨q,qn,qe⟩|pr
    · exact (qn (mem_chargedRows.mp ip (by rw [qe]; exact mem_singleton_self _))).elim
    · exact pr.1
  have bare (i : I) (np : i ∉ P) : ∃ q, q ∉ C ∧ B i = {q} := by
    have ir : i ≠ ρ := fun he => np (he.symm ▸ rp)
    exact (s.form _ ir).resolve_right (fun pr => np (mem_chargedRows.mpr pr.2))
  have card : P.card = 4 := by
    have sub : P.biUnion B ⊆ C :=
      biUnion_subset_iff_forall_subset.mpr fun _ hi => mem_chargedRows.mp hi
    have eq : C \ P.biUnion B = {c,d} := by
      ext x
      rw [mem_sdiff,mem_insert,mem_singleton]
      constructor
      · rintro ⟨xc,xn⟩
        by_contra! hh
        obtain ⟨i,hi⟩ := s.cover hh.1 hh.2
        have ip : i ∈ P := by
          by_contra ne
          obtain ⟨q,qn,qe⟩ := bare i ne
          rw [qe,mem_singleton] at hi
          exact qn (hi ▸ xc)
        exact xn (mem_biUnion.mpr ⟨i,ip,hi⟩)
      · rintro (rfl|rfl)
        · exact ⟨s.pc,fun hm => by obtain ⟨_,_,hi⟩ := mem_biUnion.mp hm; exact s.free _ hi⟩
        · exact ⟨s.pd,fun hm => by obtain ⟨_,_,hi⟩ := mem_biUnion.mp hm; exact s.flip.free _ hi⟩
    have ds : (↑P : Set I).PairwiseDisjoint B := by
      intro i _ j _ ne
      exact disjoint_left.mpr fun {_} hi hj => ne (s.distinct hi hj)
    have ct := card_sdiff_add_card_eq_card sub
    rw [eq,card_pair s.cd,hc,card_biUnion ds,← sum_erase_add _ _ rp] at ct
    have hu (i : I) (hi : i ∈ P.erase ρ) : (B i).card = 2 :=
      pair _ (mem_erase.mp hi).2 (mem_erase.mp hi).1
    rw [sum_eq_card_nsmul hu,card_erase_of_mem rp,s.fix,card_singleton,smul_eq_mul] at ct
    omega
  refine ⟨⟨card,?_,bare,?_,fun _ _ _ hi hj => s.distinct hi hj,s.paid⟩,rp,s.fix,pair⟩
  · intro i ip
    refine ⟨?_,mem_chargedRows.mp ip⟩
    by_cases ir : i = ρ
    · rw [ir,s.fix]; exact Or.inl (card_singleton _)
    · exact Or.inr (pair i ip ir)
  · intro x nx
    exact s.cover (fun e => nx (e.symm ▸ s.pc)) (fun e => nx (e.symm ▸ s.pd))

theorem priority_exists (v : I → G → ℝ) (C : Finset G) (h : G) :
    ∃ p, Priority v C h p := by
  classical
  let a := Fintype.equivFin I
  let p := fun i => if Top v C i h then (a i).val else Fintype.card I + (a i).val
  have gt (i j : I) (hi : Top v C i h) (hj : ¬Top v C j h) : p i < p j := by
    rw [show p i = _ from ite_eq_left hi,show p j = _ from ite_eq_right hj]
    have := (a i).isLt
    omega
  refine ⟨p,?_,gt⟩
  intro i j e
  by_cases hi : Top v C i h
  · by_cases hj : Top v C j h
    · exact a.injective (Fin.ext (by simpa [p,hi,hj] using e))
    · exact ((gt _ _ hi hj).ne e).elim
  · by_cases hj : Top v C j h
    · exact ((gt _ _ hj hi).ne e.symm).elim
    · exact a.injective (Fin.ext (by simpa [p,hi,hj] using e))

/-- Lexicographic maximum. Earlier rows need only be protected weakly in
the comparison, so a new improving path may move several such rows. -/
theorem optimise (s : Deck v C h ρ B c d) (pr : Priority v C h p) :
    ∃ A e f, Deck v C h ρ A e f ∧ Optimal v C h ρ A p := by
  classical
  let Good (U : I → Finset G) := ∃ e f, Deck v C h ρ U e f
  let Best (k : ℕ) (U : I → Finset G) :=
    ∀ i, p i < k → ∀ V, Good V →
      (∀ j, p j < p i → value v j (U j) ≤ value v j (V j)) →
      value v i (V i) ≤ value v i (U i)
  have run (k : ℕ) : ∃ U, Good U ∧ Best k U := by
    induction k with
    | zero =>
      exact ⟨B,⟨c,d,s⟩,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨U,hu,bu⟩ := ih
      by_cases ex : ∃ r, p r = k
      · obtain ⟨r,rk⟩ := ex
        let L := univ.filter fun X => Good X ∧ Best k X
        obtain ⟨A,ha,mx⟩ := exists_max_image L (fun X => value v r (X r))
          ⟨U,mem_filter.mpr ⟨mem_univ _,hu,bu⟩⟩
        obtain ⟨sa,ba⟩ := (mem_filter.mp ha).2
        refine ⟨A,sa,?_⟩
        intro i ik V sv loss
        rcases (Nat.lt_succ_iff.mp ik).eq_or_lt with e|lt
        · have ir := pr.inj (e.trans rk.symm)
          subst i
          refine mx V (mem_filter.mpr ⟨mem_univ _,sv,?_⟩)
          intro j jk W sw lw
          have jr := jk.trans_eq rk.symm
          exact le_trans (ba j jk W sw (fun z zj => (loss z (zj.trans jr)).trans (lw z zj)))
            (loss _ jr)
        · exact ba _ lt V sv loss
      · refine ⟨U,hu,?_⟩
        intro i ik
        exact bu i (lt_of_le_of_ne (Nat.lt_succ_iff.mp ik) (fun e => ex ⟨i,e⟩))
  obtain ⟨A,⟨e,f,sa⟩,ba⟩ := run (univ.sup p + 1)
  refine ⟨A,e,f,sa,?_⟩
  intro V a b sv i
  exact ba i (Nat.lt_succ_of_le (le_sup (f:=p) (mem_univ i))) V ⟨a,b,sv⟩

theorem Optimal.pareto (o : Optimal v C h ρ B p)
    {A : I → Finset G} {e f : G} (s : Deck v C h ρ A e f)
    (weak : ∀ j, value v j (B j) ≤ value v j (A j))
    (gain : ∃ i, value v i (B i) < value v i (A i)) : False := by
  obtain ⟨i,hi⟩ := gain
  exact (o A e f s i (fun j _ => weak j)).not_gt hi

theorem Optimal.earlier (o : Optimal v C h ρ B p)
    {A : I → Finset G} {e f : G} (s : Deck v C h ρ A e f)
    (ij : p i < p j) (weak : ∀ k, k ≠ j → value v k (B k) ≤ value v k (A k))
    (gain : value v i (B i) < value v i (A i)) : False := by
  exact (o A e f s i (fun k ki => weak k (fun eq => (ki.trans ij).ne (congrArg p eq)))).not_gt gain

theorem Optimal.clear (o : Optimal v C h ρ B p) (s : Deck v C h ρ B c d) :
    Clear (Edge v ρ B) := by
  apply clear_of_no_rotation
  intro σ step gain
  have fix : σ ρ = ρ := (step ρ).resolve_right (fun e => e.1 rfl)
  have loss (i) : value v i (B i) ≤ value v i ((B ∘ σ) i) := noLoss (step i)
  refine o.pareto (A:=B ∘ σ) (e:=c) (f:=d) ?_ loss ?_
  · exact ⟨s.peak,by simp [fix,s.fix],s.pc,s.pd,s.cd,
      fun i g hg => (s.paid i g hg).trans (loss i),
      fun x => by rw [count_perm]; exact s.stock x,
      fun i hi => s.form _ (fun e => hi (σ.injective (e.trans fix.symm)))⟩
  · obtain ⟨i,e⟩ := gain
    exact ⟨i,e.2.2⟩

/-- Each priority list is reoptimised from the physical witness. The split
must be tested on the resulting maximum, not on the starting placement. -/
theorem selected (s : Reserve v C h ρ P B) (dcut : Cut v C D h)
    (hc : C.card = 9) (pr : Priority v C h p) :
    ∃ A e f, Deck v C h ρ A e f ∧ Optimal v C h ρ A p ∧
      ((lowRows v C (chargedRows C A) h).card ≤ 1 ∨
       Protected v C D h ρ (chargedRows C A) A) := by
  obtain ⟨a,b,start⟩ := s.deck hc
  obtain ⟨A,e,f,sa,o⟩ := optimise start pr
  exact ⟨A,e,f,sa,o,(sa.reserve hc).low_or_protected dcut⟩

end
#print axioms Reserve.deck
#print axioms Deck.reserve
#print axioms priority_exists
#print axioms Optimal.clear
#print axioms selected
end EFXNPlusFive.Homogeneous

