import EFXNPlusFive.ProtectedBare
import EFXNPlusFive.ProtectedThree

/-! The finite alternation in the reserved entrance [1693]. The abstract
three-source calculation is separated from the priced rotations that
supply its hypotheses. No implication from a graph badge to a physical
allocation is made. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet

variable {I G : Type*}

section Triangle
variable [DecidableEq I] {S : Finset I} {E : Bool → I → I → Prop}

structure TwoColour (S : Finset I) (E : Bool → I → I → Prop) : Prop where
  size : S.card ≤ 3
  endpoints : ∀ k i j, E k i j → i ∈ S ∧ j ∈ S
  loop : ∀ k i, ¬ E k i i
  noOpp : ∀ k i j, E k i j → ¬ E (!k) j i

theorem fourth (h : S.card ≤ 3) {a b c d : I}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (db : d ≠ b) (dc : d ≠ c) : d = a := by
  by_contra da
  have hs : ({a,b,c,d} : Finset I) ⊆ S :=
    insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  have hfour : ({a,b,c,d} : Finset I).card = 4 := by
    simp [ab,ac,bc,(Ne.symm da),db.symm,dc.symm]
  have := card_le_card hs
  omega

theorem ThreeChain (h : TwoColour S E) (k : Bool) {a b c d : I}
    (e₁ : E k b a) (e₂ : E (!k) c b) (e₃ : E k d c) : d = a := by
  have ab : a ≠ b := fun eq => h.loop k b (eq ▸ e₁)
  have bc : b ≠ c := fun eq => h.loop (!k) c (eq ▸ e₂)
  have cd : d ≠ c := fun eq => h.loop k c (eq ▸ e₃)
  have ac : a ≠ c := fun eq => h.noOpp k b a e₁ (eq.symm ▸ e₂)
  have db : d ≠ b := by
    intro eq
    subst d
    have he := h.noOpp (!k) c b e₂
    apply he
    simpa using e₃
  exact fourth h.size (h.endpoints _ _ _ e₁).2 (h.endpoints _ _ _ e₁).1
    (h.endpoints _ _ _ e₂).1 (h.endpoints _ _ _ e₃).1 ab ac bc db cd

/-- Six successive opposite-colour predecessor steps force the same
directed triangle in both colours. The outputs preserve actual vertex
identities, not a relabelling by an arbitrary symmetry. -/
theorem six_steps (h : TwoColour S E) {a b c d e f g : I}
    (e₁ : E false b a) (e₂ : E true c b) (e₃ : E false d c)
    (e₄ : E true e d) (e₅ : E false f e) (e₆ : E true g f) :
    d = a ∧ e = b ∧ f = c ∧ g = a ∧
    (∀ k, E k b a ∧ E k c b ∧ E k a c) := by
  have da := ThreeChain h false e₁ e₂ e₃
  have eb := ThreeChain h true e₂ e₃ e₄
  have fc := ThreeChain h false e₃ e₄ e₅
  have gd := ThreeChain h true e₄ e₅ e₆
  refine ⟨da,eb,fc,gd.trans da,?_⟩
  intro k
  cases k
  · exact ⟨e₁,by simpa only [fc,eb] using e₅,by simpa only [da] using e₃⟩
  · exact ⟨by simpa only [eb,da] using e₄,e₂,by simpa only [gd,da,fc] using e₆⟩

/-- At the triangle, an edge to the target has a unique possible paired
origin in either colour. A bare origin is not ruled out by this lemma. -/
theorem only_origin (h : TwoColour S E) {a b c i : I}
    (tri : ∀ k, E k b a ∧ E k c b ∧ E k a c)
    (k : Bool) (hi : E k i a) : i = b := by
  have ab : a ≠ b := fun he => h.loop false b (he ▸ (tri false).1)
  have bc : b ≠ c := fun he => h.loop false c (he ▸ (tri false).2.1)
  have ac : a ≠ c := fun he => h.loop false c (he ▸ (tri false).2.2)
  have ia : i ≠ a := fun he => h.loop k a (he ▸ hi)
  have ic : i ≠ c := fun he => h.noOpp k i a hi (he.symm ▸ (tri (!k)).2.2)
  by_contra ib
  exact ia (fourth h.size (h.endpoints _ _ _ (tri false).1).2
    (h.endpoints _ _ _ (tri false).1).1 (h.endpoints _ _ _ (tri false).2.1).1
    (h.endpoints _ _ _ hi).1 ab ac bc ib ic)

/-- Repeated predecessor choices either stop on a real edge, or give
the full two-colour triangle. No arbitrary length path is needed. -/
theorem stop_or_triangle (h : TwoColour S E) {a b : I} (start : E false b a) :
    (∃ k r t, E k r t ∧ ∀ j, ¬ E (!k) j r) ∨
    ∃ u v w, ∀ k, E k v u ∧ E k w v ∧ E k u w := by
  classical
  by_cases stopped : ∃ k r t, E k r t ∧ ∀ j, ¬ E (!k) j r
  · exact Or.inl stopped
  right
  have next (k : Bool) {r t : I} (e : E k r t) : ∃ j, E (!k) j r := by
    by_contra! no
    exact stopped ⟨k,r,t,e,no⟩
  obtain ⟨c,e₂⟩ := next false start
  obtain ⟨d,e₃⟩ := next true e₂
  obtain ⟨e,e₄⟩ := next false e₃
  obtain ⟨f,e₅⟩ := next true e₄
  obtain ⟨g,e₆⟩ := next false e₅
  exact ⟨a,b,c,(six_steps h start e₂ e₃ e₄ e₅ e₆).2.2.2.2⟩

end Triangle

section Priced
variable [Fintype I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {ρ : I} {h : G} {B : I → Finset G}

/-- A source with a real two-label receipt, not an arbitrary reachable row. -/
def PairSource (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (a : I) : Prop :=
  a ≠ ρ ∧ Source v ρ B a ∧ (B a).card = 2

/-- A mixed request on the given source, including its real original arm,
buyer, spare label and strict price comparison. -/
def Request (v : I → G → ℝ) (B : I → Finset G) (pad x : G) (a t : I) : Prop :=
  x ∈ B a ∧ value v t (B t) < value v t {x,pad}

/-- The actual B continuation predating the first stopped predecessor.
A mixed continuation retains the exact destination slot and buyer. -/
def Active (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (h d : G) (b : I) : Prop :=
  (∃ z, z ≠ ρ ∧ Walk (Edge v ρ B) b z ∧ value v z (B z) < value v z {h,d}) ∨
  (∃ j u z, PairSource v ρ B j ∧ z ≠ ρ ∧ Walk (Edge v ρ B) b z ∧ Request v B d u j z)

/-- Local price data of a genuine stop. This structure is a goal for the
priced alternating argument, not an axiom of the final theorem. -/
structure Stop (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (h c d x y : G)
    (a b t : I) : Prop where
  first : PairSource v ρ B a
  last : PairSource v ρ B b
  separate : a ≠ b
  buyer : t ≠ ρ
  packet : B b = {x,y}
  path : Walk (Edge v ρ B) a t
  request : Request v B c x b t
  badBuyer : v t h < v t x
  badHolder : v b h < v b x
  noPaired : ∀ r z u, PairSource v ρ B r → Walk (Edge v ρ B) r z →
    ¬ Request v B d u a z
  next : Active v ρ B h d b

/-- A genuine incoming mixed request with a paired origin. The buyer
may be bare, but the two endpoints of the coloured edge are paired sources. -/
def Mixed (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (pad : G) (a b : I) : Prop :=
  PairSource v ρ B a ∧ PairSource v ρ B b ∧
    ∃ x t, t ≠ ρ ∧ Walk (Edge v ρ B) a t ∧ Request v B pad x b t

variable [Fintype G] [DecidableEq I] {c d : G} {p : I → ℕ}


omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem named_pair {a : I} (ha : PairSource v ρ B a) {x : G} (hx : x ∈ B a) :
    ∃ y, x ≠ y ∧ B a = {x,y} := by
  have he := card_erase_add_one hx
  obtain ⟨y,hy⟩ := card_eq_one.mp (by have := ha.2.2; omega : ((B a).erase x).card = 1)
  have hym : y ∈ (B a).erase x := hy.symm ▸ mem_singleton_self _
  refine ⟨y,(mem_erase.mp hym).1.symm,?_⟩
  rw [← insert_erase hx,hy]

theorem no_mixed_self (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p) (a : I) : ¬ Mixed v ρ B c a a := by
  rintro ⟨ha,_,x,t,ht,path,hx,need⟩
  obtain ⟨y,xy,eq⟩ := named_pair ha hx
  exact o.no_self s ha.1 ht eq xy need path

/-- Opposite-direction requests for opposite physical free labels cannot
coexist: both existing paths can be used, and the actual residual arms
become the two spare labels after the strict paid rotation. -/
theorem no_opposite (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p) {a b : I} (e₁ : Mixed v ρ B c a b) : ¬ Mixed v ρ B d b a := by
  rintro ⟨hb,ha,u,z,hz,q,hu,winz⟩
  have ab : a ≠ b := fun he => no_mixed_self s o a (he.symm ▸ e₁)
  obtain ⟨_,_,x,t,ht,pth,hx,wint⟩ := e₁
  obtain ⟨y,xy,eb⟩ := named_pair hb hx
  obtain ⟨w,uw,ea⟩ := named_pair ha hu
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info hb.1 eb xy
  obtain ⟨uc,wc,_,_,_,_,und,_⟩ := s.pair_info ha.1 ea uw
  have hy : y ∈ B b := by rw [eb]; simp
  have hw : w ∈ B a := by rw [ea]; simp
  have sep := o.no_self s hb.1 ht eb xy wint
  obtain ⟨A,deck,et,ez,weak,_,_,_⟩ :=
    s.trial2 (o.clear s) ha.1 hb.1 ht hz pth q sep yc wc
      (s.no_cross ab.symm hy hw) (packet_pair xc s.pc xnc)
      (packet_pair uc s.pd und)
      (fun g hg => (s.paid t g hg).trans wint.le)
      (fun g hg => (s.paid z g hg).trans winz.le) (fun g => by
        rw [ea,eb,mark_two xy,mark_two uw,mark_two xnc,mark_two und]
        omega)
  refine o.pareto deck ?_ ⟨t,?_⟩
  · intro i
    by_cases ht' : i = t
    · subst i; simpa only [et] using wint.le
    · by_cases hz' : i = z
      · subst i; simpa only [ez] using winz.le
      · exact weak i ht' hz'
  · simpa only [et] using wint

/-- Exactly the physical paired sources of the current deck. -/
noncomputable def sources (v : I → G → ℝ) (ρ : I) (B : I → Finset G) : Finset I :=
  by classical exact univ.filter (PairSource v ρ B)

omit [DecidableEq G] [Fintype G] [DecidableEq I] in
theorem mem_sources {a : I} : a ∈ sources v ρ B ↔ PairSource v ρ B a := by
  classical
  simp [sources]

theorem count_sources (s : Deck v C h ρ B c d) (hc : C.card = 9) : (sources v ρ B).card ≤ 3 := by
  classical
  let P := chargedRows C B
  have hpρ : ρ ∈ P := mem_chargedRows.mpr (by rw [s.fix]; exact singleton_subset_iff.mpr s.peak.1)
  have hs : sources v ρ B ⊆ P.erase ρ := by
    intro i hi
    have si := mem_sources.mp hi
    refine mem_erase.mpr ⟨si.1, mem_chargedRows.mpr ?_⟩
    rcases s.form i si.1 with ⟨q,_,hq⟩ | hy
    · have he := si.2.2
      rw [hq,card_singleton] at he
      omega
    · exact hy.2
  have hcP := (s.reserve hc).four
  change P.card = 4 at hcP
  exact (card_le_card hs).trans (by rw [card_erase_of_mem hpρ,hcP])

/-- The concrete ordinary graph at either spare satisfies the finite
three-source alternation rules. -/
theorem two_colour (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p) (hc : C.card = 9) :
    TwoColour (sources v ρ B) (fun k => Mixed v ρ B (if k then d else c)) := by
  refine ⟨count_sources s hc,?_,?_,?_⟩
  · intro k i j he
    exact ⟨mem_sources.mpr he.1,mem_sources.mpr he.2.1⟩
  · intro k i
    cases k
    · exact no_mixed_self s o i
    · exact no_mixed_self s.flip o i
  · intro k i j he
    cases k
    · exact no_opposite s o he
    · exact no_opposite s.flip o he

/-- A genuinely good active continuation, with the exact disjunction
of buyer and target-slot comparisons used in [1693] §1. -/
def Good (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (h d : G) (b : I) : Prop :=
  (∃ z, z ≠ ρ ∧ Walk (Edge v ρ B) b z ∧ value v z (B z) < value v z {h,d}) ∨
  (∃ j u z, PairSource v ρ B j ∧ z ≠ ρ ∧ Walk (Edge v ρ B) b z ∧
    Request v B d u j z ∧ (v z u ≤ v z h ∨ v j u ≤ v j h))

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem source_only {a j : I} (src : Source v ρ B j) (w : Walk (Edge v ρ B) a j) :
    a = j := by
  cases w with
  | refl => rfl
  | tail h he => exact (src _ he).elim

/-- From a good-active B, no bare source can furnish a c-request on B.
The proof constructs the actual two- or three-path completion, with
the bare label moving to the reserve rather than being charged twice. -/
theorem good_blocks_bare (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    {a b t : I} {q x : G}
    (an : a ≠ ρ) (sa : Source v ρ B a) (ea : B a = {q})
    (qC : q ∉ C) (hb : PairSource v ρ B b) (tn : t ≠ ρ)
    (path : Walk (Edge v ρ B) a t) (req : Request v B c x b t)
    (good : Good v ρ B h d b) : False := by
  obtain ⟨hxb,win⟩ := req
  obtain ⟨y,xy,eb⟩ := named_pair hb hxb
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info hb.1 eb xy
  have qy : q ≠ y := fun he => qC (he.symm ▸ yc)
  have sep := o.no_self s hb.1 tn eb xy win
  have clear := o.clear s
  obtain ⟨hr,hR⟩ := s.bare_budget nn clear no an sa ea yc qy
  have direct {z : I} (zn : z ≠ ρ) (bz : Walk (Edge v ρ B) b z)
      (wz : value v z (B z) ≤ value v z {h,d}) : False := by
    apply no
    refine s.fill2 nn clear an hb.1 tn zn path bz sep hr win.le wz ?_ hR
      (s.safe_pair hr xc s.pc xnc) (s.safe_pair hr s.peak.1 s.pd s.flip.ch.symm)
    intro g
    rw [ea,eb,mark_one,mark_two xy,mark_two qy,mark_two xnc,mark_two s.flip.ch.symm]
    omega
  rcases good with ⟨z,zn,bz,wz⟩ | ⟨j,u,z,hj,zn,bz,hu,hin⟩
  · exact direct zn bz wz.le
  obtain ⟨hm,wz⟩ := hu
  obtain ⟨w,uw,ej⟩ := named_pair hj hm
  obtain ⟨uc,wc,_,wh,_,_,ud,_⟩ := s.pair_info hj.1 ej uw
  rcases hin with hbuyer | hslot
  · apply direct zn bz
    rw [v_two _ _ ud] at wz
    rw [v_two _ _ s.flip.ch.symm]
    exact wz.le.trans (add_le_add hbuyer le_rfl)
  have ja : j ≠ a := by
    intro he
    have hc := hj.2.2
    rw [he,ea,card_singleton] at hc
    omega
  have jb : j ≠ b := fun he => (o.no_self s.flip hj.1 zn ej uw wz) (he.symm ▸ bz)
  have hpj : value v j (B j) ≤ value v j {h,w} := by
    rw [ej,v_two _ _ uw,v_two _ _ wh.symm]
    exact add_le_add hslot le_rfl
  apply no
  refine s.fill3 nn clear an hb.1 hj.1 tn zn hj.1 path bz
    (show Walk (Edge v ρ B) j j from .refl)
    (Or.inl sep)
    (Or.inr (fun w => ja (source_only hj.2.1 w).symm))
    (Or.inr (fun w => jb (source_only hj.2.1 w).symm))
    hr win.le wz.le hpj ?_ hR (s.safe_pair hr xc s.pc xnc)
    (s.safe_pair hr uc s.pd ud) (s.safe_pair hr s.peak.1 wc wh.symm)
  intro g
  rw [ea,eb,ej,mark_one,mark_two xy,mark_two uw,mark_two qy,
    mark_two xnc,mark_two ud,mark_two wh.symm]
  omega

#print axioms good_blocks_bare
#print axioms no_opposite
#print axioms two_colour
end Priced

#print axioms six_steps
#print axioms only_origin
end EFXNPlusFive.Homogeneous.ProtectedStop
