import EFXNPlusFive.ProtectedTriangle

/-! Price tests at the last paired-origin mixed buyer. Prioritising the
actual earlier strict buyer allows only the tested endpoint to lose
utility. Both tests keep real paid whole packets. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {ρ a b j t u w : I}
  {B : I → Finset G} {h c d : G} {p : I → ℕ}

omit [Fintype G] in
theorem four_stock {X S : Finset G} (hs : S ⊆ X)
    (hc : X.card = 4) (hs2 : S.card = 2) :
    ∃ e f, e ∈ X ∧ f ∈ X ∧ e ≠ f ∧
      ∀ g, mark S g + bit e g + bit f g = mark X g := by
  have ch : (X \ S).card = 2 := by rw [card_sdiff_of_subset hs,hc,hs2]
  obtain ⟨e,f,ef,eq⟩ := card_eq_two.mp ch
  refine ⟨e,f,(mem_sdiff.mp (eq.symm ▸ mem_insert_self e {f})).1,
    (mem_sdiff.mp (eq.symm ▸ (by simp : f ∈ ({e,f} : Finset G)))).1,ef,?_⟩
  intro g
  rw [add_assoc,← mark_two ef,← eq]
  by_cases hm : g ∈ S
  · have hx : g ∈ X := hs hm
    have hn : g ∉ X \ S := fun h => (mem_sdiff.mp h).2 hm
    simp only [mark,hm,hx,hn,ite_true,ite_false,add_zero]
  · by_cases hx : g ∈ X
    · have hh : g ∈ X \ S := mem_sdiff.mpr ⟨hx,hm⟩
      simp only [mark,hm,hx,hh,ite_true,ite_false,zero_add]
    · have hh : g ∉ X \ S := fun h => hx (mem_sdiff.mp h).1
      simp only [mark,hm,hx,hh,ite_false,zero_add]

/-- Keep the untouched third pair. An earlier strict award leaves the
later buyer unable to fund any pair from the residual four labels. -/
theorem last_two_cheap (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (an : a ≠ ρ) (jn : j ≠ ρ) (tn : t ≠ ρ) (un : u ≠ ρ)
    (ord : p u < p t)
    (at' : Walk (Edge v ρ B) a t) (ju : Walk (Edge v ρ B) j u)
    (sep : ¬ Walk (Edge v ρ B) j t)
    {P X : Finset G} (pP : Packet C P) (xC : X ⊆ C) (x4 : X.card = 4)
    (win : value v u (B u) < value v u P)
    (stock : ∀ g, mark P g + mark X g = mark (B a) g + mark (B j) g + bit c g + bit d g) :
    ∀ S ⊆ X, S.card = 2 → ∃ g ∈ C, value v t S < v t g := by
  classical
  intro S hsub hS
  by_contra! hbad
  obtain ⟨e,f,he,hf,ef,hm⟩ := four_stock hsub x4 hS
  obtain ⟨A,ok,_,au,keep,_,_,_⟩ := s.trial2 (o.clear s) an jn tn un
    at' ju sep (xC he) (xC hf) ef (.inr ⟨hS,hsub.trans xC⟩) pP hbad
    (fun g hg => (s.paid u g hg).trans win.le)
    (fun g => by have := stock g; have := hm g; omega)
  refine o.earlier ok ord ?_ (by simpa [au] using win)
  intro i hi
  by_cases eu : i = u
  · subst i; simpa [au] using win.le
  · exact keep i hi eu

/-- The two strict complementary routes give the second residual-four
test. The selected buyer at t alone may lose its old receipt. -/
theorem last_three_cheap (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (an : a ≠ ρ) (jn : j ≠ ρ) (bn : b ≠ ρ)
    (tn : t ≠ ρ) (un : u ≠ ρ) (wn : w ≠ ρ) (ord : p u < p t)
    (at' : Walk (Edge v ρ B) a t) (ju : Walk (Edge v ρ B) j u)
    (bw : Walk (Edge v ρ B) b w)
    (saj : Separated (Edge v ρ B) a t j u)
    (sab : Separated (Edge v ρ B) a t b w)
    (sjb : Separated (Edge v ρ B) j u b w)
    {P Q X : Finset G} (pP : Packet C P) (pQ : Packet C Q) (xC : X ⊆ C)
    (x4 : X.card = 4)
    (wP : value v u (B u) < value v u P) (wQ : value v w (B w) < value v w Q)
    (stock : ∀ g, mark P g + mark Q g + mark X g =
      mark (B a) g + mark (B j) g + mark (B b) g + bit c g + bit d g) :
    ∀ S ⊆ X, S.card = 2 → ∃ g ∈ C, value v t S < v t g := by
  classical
  intro S hsub hS
  by_contra! hbad
  obtain ⟨e,f,he,hf,ef,hm⟩ := four_stock hsub x4 hS
  obtain ⟨A,ok,_,au,aw,keep,_⟩ := s.trial3 (o.clear s) an jn bn tn un wn
    at' ju bw saj sab sjb (xC he) (xC hf) ef (.inr ⟨hS,hsub.trans xC⟩) pP pQ hbad
    (fun g hg => (s.paid u g hg).trans wP.le) (fun g hg => (s.paid w g hg).trans wQ.le)
    (fun g => by have := stock g; have := hm g; omega)
  refine o.earlier ok ord ?_ (by simpa [au] using wP)
  intro i hi
  by_cases hu : i = u
  · subst i; simpa [au] using wP.le
  by_cases hw : i = w
  · subst i; simpa [aw] using wQ.le
  exact keep i hi hu hw

omit [Fintype I] [Fintype G] [DecidableEq I] in
/-- The tested pair families rule out every atom as active maximum
except h, once the claimed pivot outranks the foreign arms and pad d. -/
theorem high_from_two_tests (nn : ∀ i g, 0 ≤ v i g) {i : I}
    {R S : Finset G} {x : G}
    (hh : h ∈ C) (xS : x ∈ S)
    (stock : ∀ g ∈ C, g = h ∨ g ∈ R ∨ g ∈ S ∨ v i g ≤ v i x)
    (r4 : R.card = 4) (s4 : S.card = 4)
    (rcheap : ∀ P ⊆ R, P.card = 2 → ∃ g ∈ C, value v i P < v i g)
    (scheap : ∀ P ⊆ S, P.card = 2 → ∃ g ∈ C, value v i P < v i g) :
    Top v C i h := by
  obtain ⟨f,fc,ft⟩ := exists_max_image C (v i) ⟨h,hh⟩
  have exclude (Q : Finset G) (h4 : Q.card = 4)
      (cheap : ∀ P ⊆ Q, P.card = 2 → ∃ g ∈ C, value v i P < v i g) :
      ∀ z ∈ Q, v i z < v i f := by
    intro z hz
    have hh' := card_erase_add_one hz
    obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < (Q.erase z).card)
    have hr' := mem_erase.mp hr
    have sub : ({z,r} : Finset G) ⊆ Q :=
      insert_subset hz (singleton_subset_iff.mpr hr'.2)
    obtain ⟨g,hg,hv⟩ := cheap {z,r} sub (card_pair hr'.1.symm)
    have hzval : v i z ≤ value v i {z,r} :=
      single_le_sum (f := v i) (fun g _ => nn i g) (mem_insert_self _ _)
    exact (hzval.trans_lt hv).trans_le (ft g hg)
  have rx := exclude S s4 scheap x xS
  rcases stock f fc with he | he | he | he
  · exact ⟨hh,fun g hg => he ▸ ft g hg⟩
  · exact (lt_irrefl _ (exclude R r4 rcheap f he)).elim
  · exact (lt_irrefl _ (exclude S s4 scheap f he)).elim
  · exact (not_lt_of_ge he rx).elim

set_option maxHeartbeats 700000 in
/-- At any live triangle, the latest genuine paired-origin mixed buyer
is high. The later comparison is made at that actual row, even if every
source itself would be low. -/
theorem latest_high (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (ha : PairSource v ρ B a) (hb : PairSource v ρ B b) (hj : PairSource v ρ B j)
    (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    (tri : ∀ k : Bool, Mixed v ρ B (if k then d else c) a b ∧
      Mixed v ρ B (if k then d else c) b j ∧ Mixed v ρ B (if k then d else c) j a)
    {x : G} (tn : t ≠ ρ) (pa : Walk (Edge v ρ B) a t)
    (req : Request v B c x b t)
    (latest : ∀ source target buyer arm, PairSource v ρ B source →
      PairSource v ρ B target → buyer ≠ ρ → Walk (Edge v ρ B) source buyer →
      Request v B d arm target buyer → p buyer ≤ p t) :
    Top v C t h := by
  classical
  let E (k : Bool) := Mixed v ρ B (if k then d else c)
  have he : TwoColour (sources v ρ B) E := two_colour s o hc
  have orient (k : Bool) : E k a b ∧ E k j a ∧ E k b j :=
    ⟨(tri k).1,(tri k).2.2,(tri k).2.1⟩
  obtain ⟨_,_,e,u,un,ju,reu⟩ : Mixed v ρ B d j a := (tri true).2.2
  obtain ⟨_,_,f,w,wn,bw,rew⟩ : Mixed v ρ B c b j := (tri false).2.1
  obtain ⟨y,xy,bB⟩ := named_pair hb req.1
  obtain ⟨l,el,aB⟩ := named_pair ha reu.1
  obtain ⟨m,fm,jB⟩ := named_pair hj rew.1
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info hb.1 bB xy
  obtain ⟨ec,lc,_,_,_,lcc,ed,ld⟩ := s.pair_info ha.1 aB el
  obtain ⟨fc,mc,_,_,fcc,mcc,_,_⟩ := s.pair_info hj.1 jB fm
  have ewin := reu.2
  have fwin := rew.2
  have noAu := o.no_self s.flip ha.1 un aB el ewin
  have ut : u ≠ t := fun eq => noAu (eq.symm ▸ pa)
  have ord : p u < p t := lt_of_le_of_ne
    (latest j a u e hj ha un ju reu) (fun e => ut (pr.inj e))
  have noJt : ¬Walk (Edge v ρ B) j t := by
    intro wlk
    have ee : E false j b := ⟨hj,hb,x,t,tn,wlk,req⟩
    exact aj (only_origin he orient false ee).symm
  have noBt := o.no_self s hb.1 tn bB xy req.2
  have noBu : ¬Walk (Edge v ρ B) b u := by
    intro wlk
    have ee : E true b a := ⟨hb,ha,e,u,un,wlk,reu⟩
    have rot (k : Bool) : E k j a ∧ E k b j ∧ E k a b :=
      ⟨(tri k).2.2,(tri k).2.1,(tri k).1⟩
    exact bj (only_origin he rot true ee)
  have fl := s.no_cross aj.symm (show f ∈ B j by simp [jB]) (show l ∈ B a by simp [aB])
  have ml := s.no_cross aj.symm (show m ∈ B j by simp [jB]) (show l ∈ B a by simp [aB])
  have xl := s.no_cross ab.symm (show x ∈ B b by simp [bB]) (show l ∈ B a by simp [aB])
  have yl := s.no_cross ab.symm (show y ∈ B b by simp [bB]) (show l ∈ B a by simp [aB])
  have xm := s.no_cross bj (show x ∈ B b by simp [bB]) (show m ∈ B j by simp [jB])
  have ym := s.no_cross bj (show y ∈ B b by simp [bB]) (show m ∈ B j by simp [jB])
  let R : Finset G := {f,m,l,c}
  let S : Finset G := {x,y,l,m}
  have r4 : R.card = 4 := by simp [R,fm,fl,fcc,ml,mcc,lcc]
  have s4 : S.card = 4 := by simp [S,xy,xl,xm,yl,ym,ml.symm]
  have rcheap : ∀ P ⊆ R, P.card = 2 → ∃ g ∈ C, value v t P < v t g := by
    refine last_two_cheap s o ha.1 hj.1 tn un ord pa ju noJt
      (packet_pair ec s.pd ed) (insert_subset fc (insert_subset mc
        (insert_subset lc (singleton_subset_iff.mpr s.pc)))) r4 ewin ?_
    intro q
    have fn : f ∉ ({m,l,c} : Finset G) := by simp [fm,fl,fcc]
    rw [show R = {f,m,l,c} from rfl,mark_insert fn,mark_three ml mcc lcc,
      aB,jB,mark_two el,mark_two fm,mark_two ed]
    omega
  have scheap : ∀ P ⊆ S, P.card = 2 → ∃ g ∈ C, value v t P < v t g := by
    refine last_three_cheap s o ha.1 hj.1 hb.1 tn un wn ord pa ju bw
      (Or.inl noJt) (Or.inl noBt) (Or.inl noBu)
      (packet_pair ec s.pd ed) (packet_pair fc s.pc fcc)
      (insert_subset xc (insert_subset yc (insert_subset lc (singleton_subset_iff.mpr mc))))
      s4 ewin fwin ?_
    intro q
    have xn : x ∉ ({y,l,m} : Finset G) := by simp [xy,xl,xm]
    rw [show S = {x,y,l,m} from rfl,mark_insert xn,mark_three yl ym ml.symm,
      aB,jB,bB,mark_two el,mark_two fm,mark_two xy,mark_two ed,mark_two fcc]
    omega
  have priceX : value v t (B t) < v t x + v t c := by simpa [v_two v t xnc] using req.2
  have dprice : v t d ≤ v t x := by
    have hp := o.pads s nn no t tn
    rw [v_two v t s.cd] at hp
    linarith
  have foreignA (g : G) (hg : g ∈ B a) : v t g ≤ v t x := by
    have gc : g ≠ c := s.apart hg
    have hp : value v t {g,c} ≤ value v t (B t) := by
      by_contra! bad
      obtain ⟨e,ne,old⟩ := named_pair ha hg
      exact (o.no_self s ha.1 tn old ne bad) pa
    rw [v_two v t gc] at hp
    linarith
  have foreignJ (g : G) (hg : g ∈ B j) : v t g ≤ v t x := by
    have gc : g ≠ c := s.apart hg
    have hp : value v t {g,c} ≤ value v t (B t) := by
      by_contra! bad
      have rot (k : Bool) : E k b j ∧ E k a b ∧ E k j a :=
        ⟨(tri k).2.1,(tri k).1,(tri k).2.2⟩
      have ee : E false a j := ⟨ha,hj,g,t,tn,pa,hg,bad⟩
      exact ab (only_origin he rot false ee)
    rw [v_two v t gc] at hp
    linarith
  apply high_from_two_tests nn s.peak.1 (R := R) (S := S) (x := x) (by simp [S]) _
    r4 s4 rcheap scheap
  intro g hg
  by_cases gc : g = c
  · exact Or.inr (Or.inl (by simp [R,gc]))
  by_cases gd : g = d
  · exact Or.inr (Or.inr (Or.inr (gd.symm ▸ dprice)))
  obtain ⟨r,hr⟩ := s.cover gc gd
  have hcr : r ∈ chargedRows C B := by
    by_cases hrρ : r = ρ
    · subst r
      exact mem_chargedRows.mpr (by rw [s.fix]; exact singleton_subset_iff.mpr s.peak.1)
    · rcases s.form r hrρ with ⟨q,hq,heq⟩ | hpair
      · rw [heq,mem_singleton] at hr
        exact (hq (hr ▸ hg)).elim
      · exact mem_chargedRows.mpr hpair.2
  rw [three_charged_rows s hc ha hb hj ab aj bj,mem_insert,mem_insert,mem_insert,mem_singleton] at hcr
  rcases hcr with he | he | he | he
  · exact Or.inr (Or.inr (Or.inr (foreignA _ (he ▸ hr))))
  · rw [he,bB,mem_insert,mem_singleton] at hr
    exact Or.inr (Or.inr (Or.inl (by rcases hr with rfl|rfl <;> simp [S])))
  · exact Or.inr (Or.inr (Or.inr (foreignJ _ (he ▸ hr))))
  · rw [he,s.fix,mem_singleton] at hr
    exact Or.inl hr

#print axioms latest_high
#print axioms last_two_cheap
#print axioms last_three_cheap
#print axioms high_from_two_tests
end EFXNPlusFive.Homogeneous.ProtectedStop
