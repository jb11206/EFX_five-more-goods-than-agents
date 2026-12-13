import EFXNPlusFive.ProtectedCentre

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous
open Finset PaidFour Quartet ProtectedStop
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P D : Finset I} {B : I → Finset G}
  {h c d x y : G} {ρ i j r t : I} {p : I → ℕ}


variable {a b u : I} {q : G} {R T : Finset G}


variable {l m n f g : G} {w : I}


variable {M : Finset I} {A U : I → Finset G} {e k : G} {p' : I → ℕ}


variable {z α β : G} 

namespace Round

variable (s : Round v C D h ρ M U b a t B c d x y p)
  (rs : Round v C D h ρ M U a b u A e k f g p')
  (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
  (gen : ∀ i, Function.Injective (value v i))
  (all : Rounds v C D h ρ M U)

include s

theorem double_gain (ea : B a = {q,α}) (eb : B b = {x,z})
    (wn : w ≠ ρ) (bw : Walk (Edge v ρ B) b w)
    (gain : value v w (B w) < value v w {z,α}) : False := by
  have qα := pair_ne s.ab_two ea
  have xz := pair_ne s.bb_two eb
  obtain ⟨qc,ac,_,_,_,_,qd,_⟩ := s.deck.pair_info s.an ea qα
  obtain ⟨xc,zc,_,_,xc',_⟩ := s.deck.pair_info s.bn eb xz
  have za := s.deck.no_cross s.ab.symm (show z ∈ B b by simp [eb])
    (show α ∈ B a by simp [ea])
  obtain ⟨H,hH,ht,hw,weak,_⟩ := s.deck.trial2 s.clear s.an s.bn s.tn wn
    s.stop.path bw s.noBt qc s.deck.pd qd (pair_pkt xc s.deck.pc xc') (pair_pkt zc ac za)
    (fun _ gc => (s.deck.paid _ _ gc).trans s.stop.request.2.le)
    (fun _ gc => (s.deck.paid _ _ gc).trans gain.le)
    (by intro i; rw [ea,eb,mark_two xc',mark_two za,mark_two qα,mark_two xz]; omega)
  apply s.opt.pareto hH _ ⟨t,by rw [ht]; exact s.stop.request.2⟩
  intro j
  by_cases jt : j = t
  · rw [jt,ht]; exact s.stop.request.2.le
  by_cases jw : j = w
  · rw [jw,hw]; exact gain.le
  exact weak _ jt jw

include nn no in
theorem inside_origin (ea : B a = {q,α}) (eb : B b = {x,z})
    (tx : Top v C b x) (wn : w ≠ ρ) (wm : w ∉ M)
    (gain : value v w (B w) < value v w {z,α}) :
    ∃ i ∈ D, i ≠ ρ ∧ Source v ρ B i ∧ Walk (Edge v ρ B) i w := by
  obtain ⟨i,ir,src,path⟩ := ordinary_origin s.clear wn
  refine ⟨i,?_,ir,src,path⟩
  by_contra out
  rcases s.reach nn no out with ai|bi
  · have xb : x ∈ B b := by simp [eb]
    have zb : z ∈ B b := by simp [eb]
    have aa : α ∈ B a := by simp [ea]
    have za := s.deck.no_cross s.ab.symm zb aa
    have xa := s.deck.no_cross s.ab.symm xb aa
    exact s.fixed_objection nn (ai.trans path) wm wn (card_pair za)
      (pair_subset (s.poolB zb) (s.poolA aa)) gain tx (s.poolB xb) s.cp
      (s.deck.apart xb) (by simp [pair_ne s.bb_two eb,xa])
      (by simp [(s.deck.apart zb).symm,(s.deck.apart aa).symm])
  · exact s.double_gain ea eb wn (bi.trans path) gain

theorem interior_test (id : i ∈ D) (ir : i ≠ ρ) (wn : w ≠ ρ) (wm : w ∉ M)
    (path : Walk (Edge v ρ B) i w)
    {Q Y Z : Finset G} (gain : value v w (B w) < value v w Q)
    (ec : e ∈ C) (kc : k ∈ C) (ek : e ≠ k)
    (pq : Packet C Q) (py : Packet C Y) (pz : Packet C Z)
    (pay : ∀ g ∈ C, v a g ≤ value v a Y) (paz : ∀ g ∈ C, v b g ≤ value v b Z)
    (bal : ∀ j, mark Q j + mark Y j + mark Z j + bit e j + bit k j =
      mark (B i) j + mark (B a) j + mark (B b) j + bit c j + bit d j) : False := by
  obtain ⟨H,hH,hw,_,_,weak,_⟩ := s.deck.trial3 s.clear ir s.an s.bn wn s.an s.bn path
    (show Walk (Edge v ρ B) a a from .refl) (show Walk (Edge v ρ B) b b from .refl)
    (Or.inr (s.no_entry id s.ad)) (Or.inr (s.no_entry id s.bd))
    (Or.inr (fun ab => s.ab (source_only s.srcB ab))) ec kc ek pq py pz
    (fun _ gc => (s.deck.paid _ _ gc).trans gain.le) pay paz bal
  apply gain.not_ge
  rw [← hw]
  apply s.opt _ _ _ hH
  intro j jw
  have nm : j ∉ M := fun jm => jw.not_ge (s.first.early _ wm _ jm).le
  exact weak j (fun e => jw.ne (congrArg p e))
    (fun e => nm (e.symm ▸ s.am)) (fun e => nm (e.symm ▸ s.bm))

include nn in
theorem interior_complete (ea : B a = {q,α}) (eb : B b = {x,z})
    (tx : Top v C b x) (tq : Top v C a q)
    (id : i ∈ D) (ir : i ≠ ρ) (src : Source v ρ B i)
    (wn : w ≠ ρ) (path : Walk (Edge v ρ B) i w)
    (gain : value v w (B w) < value v w {z,α})
    (ei : B i = {l}) (lc : l ∉ C) (la : v a l ≤ v a q) (lb : v b l ≤ v b x) :
    ∃ alloc : OwnerMap I G, IsEFX v alloc := by
  have qα := pair_ne s.ab_two ea
  have xz := pair_ne s.bb_two eb
  obtain ⟨qc,ac,_,_,_,_,qd,_⟩ := s.deck.pair_info s.an ea qα
  obtain ⟨xc,zc,_,_,xc',_⟩ := s.deck.pair_info s.bn eb xz
  have za := s.deck.no_cross s.ab.symm (show z ∈ B b by simp [eb])
    (show α ∈ B a by simp [ea])
  have lh : l ≠ h := fun he => lc (he.symm ▸ s.deck.peak.1)
  let F : I → ℝ := fun j =>
    if j = ρ then value v ρ {l,h} else if j = a then v a q
    else if j = b then v b x else value v j (B j)
  have floor (j : I) (o : G) (oc : o ∈ C) : v j o ≤ F j := by
    by_cases jρ : j = ρ
    · subst j; simpa [F] using (pay_top nn s.deck.peak
        (show h ∈ ({l,h} : Finset G) by simp) _ oc)
    by_cases ja : j = a
    · subst j; simpa [F,s.an] using tq.2 _ oc
    by_cases jb : j = b
    · subst j; simpa [F,s.bn,s.ab.symm] using tx.2 _ oc
    simpa [F,jρ,ja,jb] using s.deck.paid j _ oc
  have hold (j : I) (jρ : j ≠ ρ) : F j ≤ value v j (B j) := by
    by_cases ja : j = a
    · subst j; simpa [F,s.an] using s.deck.paid a _ qc
    by_cases jb : j = b
    · subst j; simpa [F,s.bn,s.ab.symm] using s.deck.paid b _ xc
    simp [F,jρ,ja,jb]
  have cover (j : I) : v j l ≤ F j := by
    by_cases jρ : j = ρ
    · subst j; simpa [F] using in_packet nn ρ (show l ∈ ({l,h} : Finset G) by simp)
    by_cases ja : j = a
    · subst j; simpa [F,s.an] using la
    by_cases jb : j = b
    · subst j; simpa [F,s.bn,s.ab.symm] using lb
    simpa [F,jρ,ja,jb,ei,v_one] using source_pays src ir j jρ
  have ha : F a ≤ value v a {q,d} := by
    simpa [F,s.an] using in_packet nn a (show q ∈ ({q,d} : Finset G) by simp)
  have hb : F b ≤ value v b {x,c} := by
    simpa [F,s.bn,s.ab.symm] using in_packet nn b (show x ∈ ({x,c} : Finset G) by simp)
  refine s.deck.fill3_floor nn s.clear ir s.an s.bn wn s.an s.bn path
    (show Walk (Edge v ρ B) a a from .refl) (show Walk (Edge v ρ B) b b from .refl)
    (Or.inr (s.no_entry id s.ad)) (Or.inr (s.no_entry id s.bd))
    (Or.inr (fun ab => s.ab (source_only s.srcB ab))) F floor hold
    (show F ρ ≤ value v ρ {l,h} by simp [F]) ((hold w wn).trans gain.le) ha hb ?_
    (safe_two lh cover (fun j => floor j _ s.deck.peak.1))
    (safe_packet_floor nn s.deck.peak.1 floor (pair_pkt zc ac za))
    (safe_packet_floor nn s.deck.peak.1 floor (pair_pkt qc s.deck.pd qd))
    (safe_packet_floor nn s.deck.peak.1 floor (pair_pkt xc s.deck.pc xc'))
  intro j
  rw [ea,eb,ei,mark_two lh,mark_two za,mark_two qd,mark_two xc',mark_one,
    mark_two qα,mark_two xz]
  omega

/- The only new two-good head. Fixed buyers reached from the outside
are excluded before assigning a D source; a D bare good is either used
as an actual singleton or covered by both mobile prices. -/
include nn no in
theorem fixed_cross (ea : B a = {q,α}) (eb : B b = {x,z})
    (tx : Top v C b x) (tq : Top v C a q) (wn : w ≠ ρ) (wm : w ∉ M) :
    value v w {z,α} ≤ value v w (B w) := by
  by_contra! gain
  obtain ⟨i,id,ir,src,path⟩ := s.inside_origin nn no ea eb tx wn wm gain
  have qα := pair_ne s.ab_two ea
  have xz := pair_ne s.bb_two eb
  obtain ⟨qc,ac,_,_,qc',_,qd,_⟩ := s.deck.pair_info s.an ea qα
  obtain ⟨xc,zc,_,_,xc',_,xd,_⟩ := s.deck.pair_info s.bn eb xz
  have za := s.deck.no_cross s.ab.symm (show z ∈ B b by simp [eb])
    (show α ∈ B a by simp [ea])
  have pq := pair_pkt zc ac za
  have px := pair_pkt xc s.deck.pc xc'
  have py := pair_pkt qc s.deck.pc qc'
  have payx := pay_top nn tx (show x ∈ ({x,c} : Finset G) by simp)
  have payq := pay_top nn tq (show q ∈ ({q,c} : Finset G) by simp)
  rcases s.deck.form i ir with ⟨l,lc,ei⟩|⟨two,sub⟩
  · have pl : Packet C {l} := Or.inl ⟨l,lc,rfl⟩
    by_cases al : v a q ≤ v a l
    · refine s.interior_test id ir wn wm path gain qc s.deck.pd qd pq pl px
        (by intro g gc; rw [v_one]; exact (tq.2 g gc).trans al) payx ?_
      intro j
      rw [ei,ea,eb,mark_two za,mark_two xc',mark_two qα,mark_two xz]
      omega
    by_cases bl : v b x ≤ v b l
    · refine s.interior_test id ir wn wm path gain xc s.deck.pd xd pq py pl payq
        (by intro g gc; rw [v_one]; exact (tx.2 g gc).trans bl) ?_
      intro j
      rw [ei,ea,eb,mark_two za,mark_two qc',mark_two qα,mark_two xz]
      omega
    exact no (s.interior_complete nn ea eb tx tq id ir src wn path gain ei lc
      (le_of_not_ge al) (le_of_not_ge bl))
  · obtain ⟨m,n,mn,ei⟩ := card_eq_two.mp two
    refine s.interior_test id ir wn wm path gain (sub (show m ∈ B i by simp [ei]))
      (sub (show n ∈ B i by simp [ei])) mn pq (pair_pkt qc s.deck.pd qd) px
      (pay_top nn tq (by simp)) payx ?_
    intro j
    rw [ea,eb,ei,mark_two za,mark_two qd,mark_two xc',mark_two qα,mark_two xz,mark_two mn]
    omega

end Round
end
#print axioms Round.double_gain
#print axioms Round.interior_test
#print axioms Round.interior_complete
#print axioms Round.fixed_cross
end EFXNPlusFive.Homogeneous
