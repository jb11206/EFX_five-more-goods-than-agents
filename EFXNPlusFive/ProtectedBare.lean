import EFXNPlusFive.ProtectedMoves

/-! The residual bank on every bare-source cone and the initial h-demand.
No priority order is used beyond genuine Pareto optimality. -/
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


/-- A paid, strict replacement of a source along a single path is impossible. -/
theorem Optimal.ban1 (o : Optimal v C h ρ B p) (s : Deck v C h ρ B c d)
    (an : a ≠ ρ) (tn : t ≠ ρ) (path : Walk (Edge v ρ B) a t)
    {Y : Finset G} {e f : G} (ec : e ∈ C) (fc : f ∈ C) (ef : e ≠ f)
    (pkt : Packet C Y) (win : value v t (B t) < value v t Y)
    (bal : ∀ w, mark Y w + bit e w + bit f w = mark (B a) w + bit c w + bit d w) :
    False := by
  obtain ⟨A,sa,ay,loss,_⟩ := s.trial1 (o.clear s) an tn path ec fc ef pkt
    (fun g hg => (s.paid t g hg).trans win.le) bal
  refine o.pareto sa ?_ ⟨t,by rwa [ay]⟩
  intro i
  by_cases it : i = t
  · rw [it,ay]; exact win.le
  · exact loss _ it

/-- A mixed strict buyer cannot be reached from that pair's own row.
No source assumption is made: this also excludes an internal suffix. -/
theorem Optimal.no_self (o : Optimal v C h ρ B p) (s : Deck v C h ρ B c d)
    (an : a ≠ ρ) (tn : t ≠ ρ) (ea : B a = {x,y}) (xy : x ≠ y)
    (win : value v t (B t) < value v t {x,c}) :
    ¬Walk (Edge v ρ B) a t := by
  intro path
  obtain ⟨xc,yc,_,_,xn,_,_,yn⟩ := s.pair_info an ea xy
  refine o.ban1 s an tn path yc s.pd yn (packet_pair xc s.pc xn) win ?_
  intro w
  rw [ea,mark_two xy,mark_two xn]; omega

theorem Optimal.arm_pad (o : Optimal v C h ρ B p) (s : Deck v C h ρ B c d)
    (an : a ≠ ρ) (ea : B a = {x,y}) (xy : x ≠ y) :
    v a c ≤ v a y := by
  have xc := s.apart (i:=a) (x:=x) (by simp [ea])
  by_contra! lt
  refine o.no_self s an an ea xy ?_ .refl
  rw [ea,v_two _ _ xy,v_two _ _ xc]
  exact add_lt_add_right lt _

theorem Optimal.pad_pair (o : Optimal v C h ρ B p) (s : Deck v C h ρ B c d)
    (an : a ≠ ρ) (tn : t ≠ ρ) (ea : B a = {x,y}) (xy : x ≠ y)
    (path : Walk (Edge v ρ B) a t) : value v t {c,d} ≤ value v t (B t) := by
  obtain ⟨xc,yc,_⟩ := s.pair_info an ea xy
  by_contra! win
  refine o.ban1 s an tn path xc yc xy (packet_pair s.pc s.pd s.cd) win ?_
  intro w
  rw [ea,mark_two xy,mark_two s.cd]; omega

/-- If the reserve can pay the bare source q with h and d, c appends
at q directly.  This uses both physical heads even if c costs zero. -/
theorem Deck.append_bare (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clr : Clear (Edge v ρ B)) (an : a ≠ ρ) (src : Source v ρ B a) (qa : B a = {q})
    (hq : v ρ q ≤ value v ρ {h,d}) : ∃ A : OwnerMap I G, IsEFX v A := by
  have cover : v ρ h ≤ value v ρ {h,d} := in_packet nn _ (by simp)
  have qc : q ≠ c := s.apart (i:=a) (by simp [qa])
  have hpay (i) : v i q ≤ cost v ρ B {h,d} i := by
    have k := source_cost an src (R:={h,d}) (by simpa [qa] using hq) i
    simpa [qa] using k
  refine s.fill1 nn clr an an .refl cover (P:={q,c}) ?_ ?_
    (s.safe_pair cover s.peak.1 s.pd s.flip.ch.symm)
    (safe_two qc hpay (fun i => s.budget cover i c s.pc))
  · rw [qa]; exact v_mono v nn a (by simp)
  · intro w
    rw [qa,mark_one,mark_two qc,mark_two s.flip.ch.symm]
    omega

theorem Deck.expensive (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clr : Clear (Edge v ρ B)) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (an : a ≠ ρ) (src : Source v ρ B a) (qa : B a = {q}) :
    value v ρ {h,d} < v ρ q :=
  lt_of_not_ge fun small => no (s.append_bare nn clr an src qa small)

theorem Deck.bare_budget (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clr : Clear (Edge v ρ B)) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (an : a ≠ ρ) (src : Source v ρ B a) (qa : B a = {q})
    (zc : z ∈ C) (qz : q ≠ z) :
    v ρ h ≤ value v ρ {q,z} ∧ Safe v (cost v ρ B {q,z}) {q,z} := by
  have oq : v ρ q ≤ value v ρ {q,z} := in_packet nn _ (by simp)
  have hh : v ρ h ≤ value v ρ {h,d} := in_packet nn _ (by simp)
  have cover := (hh.trans (s.expensive nn clr no an src qa).le).trans oq
  refine ⟨cover,safe_two qz ?_ (fun i => s.budget cover i z zc)⟩
  intro i
  simpa [qa] using source_cost an src (R:={q,z}) (by simpa [qa] using oq) i

/-- Every ordinary observer in the bare cone buys h with either pad. -/
theorem Deck.bare_h (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clr : Clear (Edge v ρ B)) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (an : a ≠ ρ) (src : Source v ρ B a) (qa : B a = {q})
    (tn : t ≠ ρ) (path : Walk (Edge v ρ B) a t) :
    value v t {h,d} ≤ value v t (B t) := by
  have qc : q ≠ c := s.apart (i:=a) (by simp [qa])
  obtain ⟨cover,guard⟩ := s.bare_budget nn clr no an src qa s.pc qc
  by_contra! win
  apply no
  refine s.fill1 nn clr an tn path cover win.le ?_ guard
    (s.safe_pair cover s.peak.1 s.pd s.flip.ch.symm)
  intro w
  rw [qa,mark_one,mark_two qc,mark_two s.flip.ch.symm]
  omega

theorem Deck.bare_pads (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clr : Clear (Edge v ρ B)) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (an : a ≠ ρ) (src : Source v ρ B a) (qa : B a = {q})
    (tn : t ≠ ρ) (path : Walk (Edge v ρ B) a t) :
    value v t {c,d} ≤ value v t (B t) := by
  have qh : q ≠ h := fun he => s.away an (by simp [qa,he])
  obtain ⟨cover,guard⟩ := s.bare_budget nn clr no an src qa s.peak.1 qh
  by_contra! win
  apply no
  refine s.fill1 nn clr an tn path cover win.le ?_ guard
    (s.safe_pair cover s.pc s.pd s.cd)
  intro w
  rw [qa,mark_one,mark_two qh,mark_two s.cd]
  omega

theorem Optimal.pads (o : Optimal v C h ρ B p) (s : Deck v C h ρ B c d)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (t : I) (tn : t ≠ ρ) : value v t {c,d} ≤ value v t (B t) := by
  obtain ⟨a,an,src,path⟩ := ordinary_origin (o.clear s) tn
  rcases s.form _ an with ⟨q,_,qa⟩|⟨pair,_⟩
  · exact s.bare_pads nn (o.clear s) no an src qa tn path
  obtain ⟨x,y,xy,ea⟩ := card_eq_two.mp pair
  exact o.pad_pair s an tn ea xy path

theorem Optimal.initial (o : Optimal v C h ρ B p) (s : Deck v C h ρ B c d)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A) :
    ∃ a t, a ≠ ρ ∧ t ≠ ρ ∧ (B a).card = 2 ∧ Source v ρ B a ∧ Walk (Edge v ρ B) a t ∧
      (value v t (B t) < value v t {h,c} ∨ value v t (B t) < value v t {h,d}) := by
  have need : ∃ t, t ≠ ρ ∧
      (value v t (B t) < value v t {h,c} ∨ value v t (B t) < value v t {h,d}) := by
    by_contra! none
    apply no
    have cover : v ρ h ≤ value v ρ {h,c,d} := in_packet nn _ (by simp)
    apply s.fill0 nn cover (mark_three s.ch.symm s.flip.ch.symm s.cd)
    exact safe_three s.ch.symm s.flip.ch.symm s.cd
      (lift_cost (v_mono v nn ρ (by simp)) (fun i hi => (none i hi).1))
      (lift_cost (v_mono v nn ρ (by simp)) (fun i hi => (none i hi).2))
      (lift_cost (v_mono v nn ρ (by simp)) (o.pads s nn no))
  obtain ⟨t,tn,want⟩ := need
  obtain ⟨a,an,src,path⟩ := ordinary_origin (o.clear s) tn
  refine ⟨a,t,an,tn,?_,src,path,want⟩
  rcases s.form _ an with ⟨q,_,qa⟩|⟨pair,_⟩
  · rcases want with wc|wd
    · exact ((s.flip.bare_h nn (o.clear s) no an src qa tn path).not_gt wc).elim
    · exact ((s.bare_h nn (o.clear s) no an src qa tn path).not_gt wd).elim
  · exact pair

/-- A strict mixed buyer on a bare-source path is low, and so is the
donor of the requested arm.  For the second statement the old donor
itself is physically repaid h plus its *other* arm. -/
theorem Optimal.bare_mixed (o : Optimal v C h ρ B p) (s : Deck v C h ρ B c d)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (an : a ≠ ρ) (src : Source v ρ B a) (qa : B a = {q})
    (bn : b ≠ ρ) (eb : B b = {x,y}) (xy : x ≠ y)
    (tn : t ≠ ρ) (path : Walk (Edge v ρ B) a t)
    (win : value v t (B t) < value v t {x,c}) :
    v t h < v t x ∧ v b h < v b x := by
  obtain ⟨xc,yc,_,yh,xn,_⟩ := s.pair_info bn eb xy
  constructor
  · have le := s.flip.bare_h nn (o.clear s) no an src qa tn path
    rw [v_two _ _ s.ch.symm] at le
    rw [v_two _ _ xn] at win
    linarith
  · by_contra! high
    have qd : q ≠ d := s.flip.apart (i:=a) (by simp [qa])
    obtain ⟨hr,guard⟩ := s.bare_budget nn (o.clear s) no an src qa s.pd qd
    apply no
    refine s.fill2 nn (o.clear s) an bn tn bn path .refl (o.no_self s bn tn eb xy win)
      hr win.le (Q:={h,y}) ?_ ?_ guard (s.safe_pair hr xc s.pc xn)
      (s.safe_pair hr s.peak.1 yc yh.symm)
    · rw [eb,v_two _ _ xy,v_two _ _ yh.symm]
      exact add_le_add_left high _
    · intro w
      rw [qa,eb,mark_one,mark_two xy,mark_two xn,mark_two qd,mark_two yh.symm]
      omega

end
#print axioms Optimal.no_self
#print axioms Optimal.pads
#print axioms Optimal.initial
#print axioms Optimal.bare_mixed
end EFXNPlusFive.Homogeneous

