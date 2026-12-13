import EFXNPlusFive.HighCycleOffers

/-! A bare source and two paired sources can fund three simultaneous
strict claims only if the omitted high paired holder is the earliest
of the three. The bare label is physically moved, not copied. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet
set_option linter.unusedSectionVars false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t u w : I} {B : I → Finset G}
  {h c d x y z e f g : G} {p : I → ℕ}

namespace CycleFrame
variable (s : CycleFrame v C h ρ B c d p i k j)
include s

set_option maxHeartbeats 650000 in
/-- Replace the packets at three starts and permute the genuine
improving paths. The untouched source and reserve both stay fixed. -/
theorem three_shift (rn : r ≠ ρ) (ri : r ≠ i)
    (rt : Walk (Edge v ρ B) r t) (ku : Walk (Edge v ρ B) k u)
    (jw : Walk (Edge v ρ B) j w)
    (srk : Separated (Edge v ρ B) r t k u) (srj : Separated (Edge v ρ B) r t j w)
    (skj : Separated (Edge v ρ B) k u j w)
    {P Q Y : Finset G} (pp : Packet C P) (pq : Packet C Q) (py : Packet C Y)
    (wp : value v t (B t) < value v t P)
    (wq : value v u (B u) < value v u Q)
    (wy : value v w (B w) < value v w Y) :
    ∃ A : I → Finset G, A ρ = {h} ∧ A i = B i ∧
      (∀ a, a ≠ ρ → Packet C (A a)) ∧
      (∀ a, value v a (B a) ≤ value v a (A a)) ∧
      value v k (B k) < value v k (A k) ∧ value v j (B j) < value v j (A j) ∧
      ∀ g, count A g + mark (B r) g + mark (B k) g + mark (B j) g =
        count B g + mark P g + mark Q g + mark Y g := by
  obtain ⟨σ,st,su,sw,step⟩ := join3 (s.opt.clear s.deck) rt ku jw srk srj skj
  have tn := walk_away rt rn
  have un := walk_away ku s.middle.1
  have wn := walk_away jw s.last.1
  have fix := (step ρ tn.symm un.symm wn.symm).resolve_right (fun e => e.1 rfl)
  have fi : σ i = i := by
    obtain ⟨a,ha⟩ := σ.surjective i
    have at' : a ≠ t := fun e => ri (st.symm.trans (e ▸ ha))
    have au : a ≠ u := fun e => s.ik (ha.symm.trans (by rwa [e]))
    have aw : a ≠ w := fun e => s.ij (ha.symm.trans (by rwa [e]))
    have aa : σ a = a := (step a at' au aw).resolve_right
      (fun ed => s.first.2.1 _ (ha ▸ ed))
    rw [← ha,aa]
    exact aa
  have rk := srk.start rt ku
  have rj := srj.start rt jw
  let L := Function.update B r P
  let M := Function.update L k Q
  let N := Function.update M j Y
  let A := N ∘ σ
  have ap : A t = P := by simp [A,N,M,L,st,rk,rj]
  have aq : A u = Q := by simp [A,N,M,su,s.kj]
  have ay : A w = Y := by simp [A,N,sw]
  have other (a : I) (at' : a ≠ t) (au : a ≠ u) (aw : a ≠ w) : A a = B (σ a) := by
    have ar : σ a ≠ r := fun e => at' (σ.injective (e.trans st.symm))
    have ak : σ a ≠ k := fun e => au (σ.injective (e.trans su.symm))
    have aj : σ a ≠ j := fun e => aw (σ.injective (e.trans sw.symm))
    simp [A,N,M,L,ar,ak,aj]
  have change (a : I) : A a = B a ∧ σ a = a ∨ value v a (B a) < value v a (A a) := by
    by_cases at' : a = t
    · exact Or.inr (by rw [at',ap]; exact wp)
    by_cases au : a = u
    · exact Or.inr (by rw [au,aq]; exact wq)
    by_cases aw : a = w
    · exact Or.inr (by rw [aw,ay]; exact wy)
    rw [other a at' au aw]
    exact (step a at' au aw).imp (fun e => ⟨congrArg B e,e⟩) (fun e => e.2.2)
  refine ⟨A,by simp [A,N,M,L,fix,rn.symm,s.middle.1.symm,s.last.1.symm,s.deck.fix],
    by simp [A,N,M,L,fi,ri.symm,s.ik,s.ij],?_,?_,?_,?_,?_⟩
  · intro a an
    by_cases at' : a = t
    · rw [at',ap]; exact pp
    by_cases au : a = u
    · rw [au,aq]; exact pq
    by_cases aw : a = w
    · rw [aw,ay]; exact py
    rw [other a at' au aw]
    exact s.deck.form _ (fun e => an (σ.injective (e.trans fix.symm)))
  · intro a
    rcases change a with ⟨e,_⟩ | lt
    · exact le_of_eq (congrArg _ e.symm)
    · exact lt.le
  · refine (change k).resolve_left ?_
    intro eq
    have hku := σ.injective (eq.2.trans su.symm)
    exact lt_irrefl _ (show value v k (B k) < value v k (B k) by
      have w' : value v u (B u) < value v u (A u) := by rw [aq]; exact wq
      rw [← hku,eq.1] at w'; exact w')
  · refine (change j).resolve_left ?_
    intro eq
    have hjw := σ.injective (eq.2.trans sw.symm)
    have w' : value v w (B w) < value v w (A w) := by rw [ay]; exact wy
    rw [← hjw,eq.1] at w'
    exact lt_irrefl _ w'
  · intro g
    have h₁ := count_up B r P g
    have h₂ := count_up L k Q g
    have h₃ := count_up M j Y g
    rw [show L k = B k by simp [L,rk.symm]] at h₂
    rw [show M j = B j by simp [M,L,rj.symm,s.kj.symm]] at h₃
    rw [show count A g = count N g from count_perm N σ g]
    change count L g + _ = _ at h₁
    change count M g + _ = _ at h₂
    change count N g + _ = _ at h₃
    omega

/-- If the missing source can cover q alongside the floor, q and one
remaining atom go to the reserve. No former bare packet loses value. -/
theorem cheap_bare (hi : Top v C i h) {q : G}
    (rn : r ≠ ρ) (rs : Source v ρ B r) (br : B r = {q}) (qc : q ∉ C)
    {A : I → Finset G} (fix : A ρ = {h}) (ai : A i = B i)
    (pkt : ∀ a, a ≠ ρ → Packet C (A a))
    (weak : ∀ a, value v a (B a) ≤ value v a (A a))
    (ec : e ∈ C) (fc : f ∈ C) (fh : f ≠ h)
    (stock : ∀ g, count A g + bit q g + bit e g + bit f g = 1 + mark (B i) g)
    (low : v i q ≤ value v i {h,f}) : False := by
  have qe : q ≠ e := fun he => qc (he.symm ▸ ec)
  obtain ⟨hr,_⟩ := s.deck.bare_budget s.nn (s.opt.clear s.deck) s.no rn rs br ec qe
  let L := Function.update A i ({h,f} : Finset G)
  let T := Function.update L ρ ({q,e} : Finset G)
  have tr : T ρ = {q,e} := by simp [T]
  have ti : T i = {h,f} := by simp [T,L,s.first.1]
  have ta (a : I) (an : a ≠ ρ) (na : a ≠ i) : T a = A a := by simp [T,L,an,na]
  let F (a : I) := value v a (T a)
  have floor (a : I) (g : G) (gc : g ∈ C) : v a g ≤ F a := by
    dsimp [F]
    by_cases an : a = ρ
    · rw [an,tr]; exact (s.deck.peak.2 _ gc).trans hr
    by_cases na : a = i
    · rw [na,ti]; exact (hi.2 _ gc).trans (in_packet s.nn _ (by simp))
    rw [ta a an na]
    exact (s.deck.paid _ _ gc).trans (weak a)
  have payq (a : I) : v a q ≤ F a := by
    dsimp [F]
    by_cases an : a = ρ
    · rw [an,tr]; exact in_packet s.nn _ (by simp)
    by_cases na : a = i
    · rwa [na,ti]
    rw [ta a an na]
    have le := source_pays rs rn a an
    rw [br,v_one] at le
    exact le.trans (weak a)
  apply s.no
  refine floor_enact T (Equiv.refl I) F ?_ (fun _ => le_rfl) ?_
  · intro g
    have h₁ := count_up A i ({h,f} : Finset G) g
    have h₂ := count_up L ρ ({q,e} : Finset G) g
    rw [ai,mark_two fh.symm] at h₁
    rw [show L ρ = {h} by simp [L,s.first.1.symm,fix],mark_one,mark_two qe] at h₂
    change count L g + _ = _ at h₁
    change count T g + _ = _ at h₂
    have := stock g
    omega
  · intro a
    by_cases an : a = ρ
    · rw [an,tr]; exact safe_two qe payq (fun b => floor b e ec)
    by_cases na : a = i
    · rw [na,ti]
      exact safe_packet_floor s.nn s.deck.peak.1 floor (packet_pair s.deck.peak.1 fc fh.symm)
    rw [ta a an na]
    exact safe_packet_floor s.nn s.deck.peak.1 floor (pkt _ an)

/-- A bare path with two strict paid pairs forces the omitted holder
ahead of both used paired sources in the genuine selector order. -/
theorem bare_earliest (hi : Top v C i h) {q : G}
    (rn : r ≠ ρ) (rs : Source v ρ B r) (br : B r = {q}) (qc : q ∉ C)
    (rt : Walk (Edge v ρ B) r t) (ku : Walk (Edge v ρ B) k u)
    (jw : Walk (Edge v ρ B) j w)
    (srk : Separated (Edge v ρ B) r t k u) (srj : Separated (Edge v ρ B) r t j w)
    (skj : Separated (Edge v ρ B) k u j w)
    {P Q Y : Finset G} (pp : Packet C P) (pq : Packet C Q) (py : Packet C Y)
    (wp : value v t (B t) < value v t P)
    (wq : value v u (B u) < value v u Q)
    (wy : value v w (B w) < value v w Y)
    (ec : e ∈ C) (fc : f ∈ C) (ef : e ≠ f) (fh : f ≠ h)
    (balance : ∀ g, mark P g + mark Q g + mark Y g + bit e g + bit f g =
      mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g) :
    p i < p k ∧ p i < p j := by
  have ri : r ≠ i := by
    intro he
    have h₂ := s.first.2.2
    rw [← he,br,card_singleton] at h₂
    contradiction
  obtain ⟨A,fix,ai,pkt,weak,kg,jg,cnt⟩ := s.three_shift rn ri rt ku jw srk srj skj
    pp pq py wp wq wy
  have stock (g : G) : count A g + bit q g + bit e g + bit f g = 1 + mark (B i) g := by
    have hh := cnt g
    rw [br,mark_one] at hh
    have := s.deck.stock g
    have := balance g
    omega
  have hq : v i h ≤ v i q := by
    have hhigh := lt_of_not_ge (s.cheap_bare hi rn rs br qc fix ai pkt weak ec fc fh stock)
    exact (in_packet s.nn _ (by simp)).trans hhigh.le
  let T := Function.update A i ({q} : Finset G)
  have eq (a : I) (an : a ≠ i) : T a = A a := by simp [T,an]
  have ok : Deck v C h ρ T e f := by
    refine ⟨s.deck.peak, (eq _ s.first.1.symm).trans fix,ec,fc,ef,?_,?_,?_⟩
    · intro a g gc
      by_cases an : a = i
      · rw [an,show T i = {q} by simp [T],v_one]; exact (hi.2 _ gc).trans hq
      rw [eq _ an]
      exact (s.deck.paid _ _ gc).trans (weak _)
    · intro g
      have v₁ := count_up A i ({q} : Finset G) g
      rw [ai,mark_one] at v₁
      change count T g + _ = _ at v₁
      have := stock g
      omega
    · intro a an
      by_cases na : a = i
      · exact Or.inl ⟨q,qc,by simp [T,na]⟩
      rw [eq _ na]; exact pkt a an
  have force (a : I) (ia : i ≠ a) (gain : value v a (B a) < value v a (A a)) :
      p i < p a := by
    by_contra! bad
    have lt := lt_of_le_of_ne bad (fun he => ia (s.pr.inj he.symm))
    exact s.opt.earlier ok lt (fun l li => by rw [eq _ li]; exact weak l)
      (by rw [eq _ ia.symm]; exact gain)
  exact ⟨force k s.ik kg, force j s.ij jg⟩

end CycleFrame
end EFXNPlusFive.Homogeneous.ProtectedStop
