import EFXNPlusFive.ProtectedStop
import EFXNPlusFive.ProtectedCoverage

/-!
# Geometry at a genuine alternating stop on a protected cut

The stop is a concrete input, not an assumed theorem.  The separation,
outside coverage, quiet triple and active-price bounds are derived here.
-/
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

theorem pair_mate (eq : (B i).card = 2) (xi : x ∈ B i) :
    ∃ y, x ≠ y ∧ B i = {x,y} := by
  obtain ⟨u,w,uw,e⟩ := card_eq_two.mp eq
  rw [e,mem_insert,mem_singleton] at xi
  rcases xi with rfl|rfl
  · exact ⟨_,uw,e⟩
  · exact ⟨_,uw.symm,by rw [e,pair_comm]⟩

theorem pair_ne (eq : (B i).card = 2) (ei : B i = {x,y}) : x ≠ y := by
  intro e
  simp [ei,e] at eq

theorem Charged.paired (s : Charged v C P B) (ci : (B i).card = 2) : i ∈ P := by
  by_contra np
  obtain ⟨x,_,eq⟩ := s.bare i np
  simp [eq] at ci

theorem Charged.locate (s : Charged v C P B) (hx : x ∈ C) (hi : x ∈ B i) : i ∈ P := by
  by_contra np
  exact (mem_eligible.mp (s.single np hi)).1 hx

theorem Reserve.third (ep : Reserve v C h ρ P B) (ap : a ∈ P) (bp : b ∈ P)
    (an : a ≠ ρ) (bn : b ≠ ρ) (ab : a ≠ b) :
    ∃ j ∈ P, j ≠ ρ ∧ j ≠ a ∧ j ≠ b ∧ (B j).card = 2 ∧ P = {ρ,a,b,j} := by
  have sub : ({ρ,a,b} : Finset I) ⊆ P :=
    insert_subset ep.owner (insert_subset ap (singleton_subset_iff.mpr bp))
  have three : ({ρ,a,b} : Finset I).card = 3 := by simp [an.symm,bn.symm,ab]
  obtain ⟨j,jp,jn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({ρ,a,b} : Finset I).card < P.card by rw [ep.four,three]; decide)
  simp only [mem_insert,mem_singleton,not_or] at jn
  refine ⟨j,jp,jn.1,jn.2.1,jn.2.2,ep.pairs j jp jn.1,?_⟩
  symm
  exact eq_of_subset_of_card_le (insert_subset ep.owner (insert_subset ap
    (insert_subset bp (singleton_subset_iff.mpr jp))))
    (by simp [ep.four,an.symm,bn.symm,ab,Ne.symm jn.1,Ne.symm jn.2.1,Ne.symm jn.2.2])

/-- A third row at an actual stop, with all relevant physical identities. -/
structure Third (ρ a b j : I) (P : Finset I) (B : I → Finset G) : Prop where
  mem : j ∈ P
  ordinary : j ≠ ρ
  ja : j ≠ a
  jb : j ≠ b
  pair : (B j).card = 2
  all : P = {ρ,a,b,j}

namespace ProtectedStop.Stop

variable (z : Stop v ρ B h c d x y a b t) (ep : Protected v C D h ρ P B)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)

include z

theorem xy : x ≠ y := pair_ne z.last.2.2 z.packet

theorem noB (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p) :
    ¬Walk (Edge v ρ B) b t :=
  o.no_self s z.last.1 z.buyer z.packet z.xy z.request.2

include ep

theorem third : ∃ j, Third ρ a b j P B := by
  obtain ⟨j,jp,jn,ja,jb,jc,all⟩ := ep.third (ep.paired z.first.2.2)
    (ep.paired z.last.2.2) z.first.1 z.last.1 z.separate
  exact ⟨j,jp,jn,ja,jb,jc,all⟩

theorem t_out : t ∉ D := by
  intro td
  have xc := (ep.active _ (ep.paired z.last.2.2)).2 z.request.1
  exact z.badBuyer.not_ge ((ep.cut.common _ td).2 _ xc)

theorem b_out : b ∈ P \ D := by
  have bp := ep.paired z.last.2.2
  have xc := (ep.active _ bp).2 z.request.1
  exact mem_sdiff.mpr ⟨bp,fun bd => z.badHolder.not_ge ((ep.cut.common _ bd).2 _ xc)⟩

theorem both (ad : a ∉ D) : P \ D = {a,b} :=
  ep.exterior (mem_sdiff.mpr ⟨ep.paired z.first.2.2,ad⟩) (z.b_out ep) z.separate

theorem no_entry (ad : a ∉ D) (id : i ∈ D) (ud : u ∉ D) :
    ¬Walk (Edge v ρ B) i u := by
  refine ep.sealed ?_ id ud
  intro k kp
  rw [z.both ep ad,mem_insert,mem_singleton] at kp
  rcases kp with rfl|rfl
  · exact z.first.2.1
  · exact z.last.2.1

theorem third_split (th : Third ρ a b j P B) :
    (j ∈ D ∧ ¬Walk (Edge v ρ B) j t) ∨
    (¬Source v ρ B j ∧ Walk (Edge v ρ B) j t) := by
  by_cases ad : a ∈ D
  · obtain ⟨k,kp,kb,ks,_,_,kt⟩ := ep.cross_second ad (z.b_out ep) z.last.2.1 (z.t_out ep) z.path
    obtain ⟨km,kd⟩ := mem_sdiff.mp kp
    have kn : k ≠ ρ := fun e => kd (e.symm ▸ ep.inside)
    have ka : k ≠ a := fun e => kd (e.symm ▸ ad)
    have kj : k = j := by simpa [th.all,kn,ka,kb] using km
    subst k
    exact Or.inr ⟨ks,kt⟩
  · have jd : j ∈ D := by
      by_contra nd
      have jo := mem_sdiff.mpr ⟨th.mem,nd⟩
      rw [z.both ep ad,mem_insert,mem_singleton] at jo
      exact th.jb (jo.resolve_left th.ja)
    exact Or.inl ⟨jd,z.no_entry ep ad jd (z.t_out ep)⟩

include s o nn no

theorem origins (ud : u ∉ D) : Walk (Edge v ρ B) a u ∨ Walk (Edge v ρ B) b u := by
  by_cases ad : a ∈ D
  · exact ep.cross_reach s nn (o.clear s) no ad (z.b_out ep) z.last.2.1 (z.t_out ep) z.path ud
  · exact ep.both_reach s nn (o.clear s) no (mem_sdiff.mpr ⟨ep.paired z.first.2.2,ad⟩)
      (z.b_out ep) z.separate ud

/-- Every arm of the supplying source is quiet with d. An outside buyer
would have a paired origin; an inside buyer is high and cannot have a
bare origin, by the physical reserve switch. -/
theorem quiet (la : l ∈ B a) (un : u ≠ ρ) :
    value v u {l,d} ≤ value v u (B u) := by
  by_contra! win
  have req : Request v B d l a u := ⟨la,win⟩
  have ud : u ∈ D := by
    by_contra ud
    rcases z.origins ep s o nn no ud with au|bu
    · exact z.noPaired a u l z.first au req
    · exact z.noPaired b u l z.last bu req
  obtain ⟨r,rn,src,path⟩ := ordinary_origin (o.clear s) un
  rcases s.form r rn with ⟨q,_,eq⟩|⟨pair,_⟩
  · obtain ⟨m,lm,ea⟩ := pair_mate z.first.2.2 la
    have hi := (o.bare_mixed s.flip nn no rn src eq z.first.1 ea lm un path win).1
    exact hi.not_ge ((ep.cut.common _ ud).2 _ ((ep.active _ (ep.paired z.first.2.2)).2 la))
  · exact z.noPaired r u l ⟨rn,src,pair⟩ path req

theorem heads (ea : B a = {l,m}) (lm : l ≠ m)
    (R : Finset G) (rho : ∀ g ∈ ({l,m,d} : Finset G),
      value v ρ (({l,m,d} : Finset G).erase g) ≤ value v ρ R) :
    Safe v (cost v ρ B R) {l,m,d} := by
  obtain ⟨_,_,_,_,_,_,ld,md⟩ := s.pair_info z.first.1 ea lm
  have q (i : I) (ir : i ≠ ρ) : value v i {l,m} ≤ value v i (B i) := by
    simpa [ea] using source_pays z.first.2.1 z.first.1 i ir
  apply safe_three lm ld md
  · apply lift_cost _ q
    simpa [erase_insert_of_ne ld,erase_insert_of_ne md] using rho d (by simp)
  · apply lift_cost _ (fun i ir => z.quiet ep s o nn no (l:=l) (by simp [ea]) ir)
    simpa [erase_insert_of_ne lm,md] using rho m (by simp)
  · apply lift_cost _ (fun i ir => z.quiet ep s o nn no (l:=m) (by simp [ea]) ir)
    simpa [lm,ld] using rho l (by simp)

/-- The quiet append at A cannot coexist with h+c at the reserve.
A *physical deletion* at the reserve must exceed this price. -/
theorem quiet_cost (ea : B a = {l,m}) (lm : l ≠ m) :
    ∃ g ∈ ({l,m,d} : Finset G),
      value v ρ {h,c} < value v ρ (({l,m,d} : Finset G).erase g) := by
  by_contra! cheap
  obtain ⟨_,_,_,_,_,_,ld,md⟩ := s.pair_info z.first.1 ea lm
  have hr : v ρ h ≤ value v ρ {h,c} := in_packet nn ρ (by simp)
  apply no
  refine s.fill1 nn (o.clear s) z.first.1 z.first.1 .refl hr (P:={l,m,d}) ?_ ?_
    (s.safe_pair hr s.peak.1 s.pc s.ch.symm) (z.heads ep s o nn no ea lm _ cheap)
  · rw [ea]; exact v_mono v nn a (by simp)
  · intro g
    rw [ea,mark_two lm,mark_three lm ld md,mark_two s.ch.symm]
    omega

theorem quiet_full (ea : B a = {l,m}) (lm : l ≠ m) :
    v ρ h ≤ value v ρ {l,m,d} ∧ Safe v (cost v ρ B {l,m,d}) {l,m,d} := by
  obtain ⟨g,_,hg⟩ := z.quiet_cost ep s o nn no ea lm
  have hh : v ρ h ≤ value v ρ {h,c} := in_packet nn ρ (by simp)
  exact ⟨(hh.trans hg.le).trans (v_mono v nn ρ (erase_subset _ _)),
    z.heads ep s o nn no ea lm _ (fun k _ => v_mono v nn ρ (erase_subset _ _))⟩

omit ep nn no in
/-- Replacing A by the distant mixed request, leaving B the other arm
of its own pair and the named A arm. Equality is already impossible. -/
theorem cheaper_path (r : I) (rn : r ≠ ρ) (rb : r ≠ b)
    (path : Walk (Edge v ρ B) r t) (er : B r = {f,g}) (fg : f ≠ g) :
    v b f < v b x := by
  obtain ⟨fc,gc,_,_,_,_,_,gd⟩ := s.pair_info rn er fg
  obtain ⟨xc,yc,_,_,xn,_⟩ := s.pair_info z.last.1 z.packet z.xy
  have fy : f ≠ y := s.no_cross rb (by simp [er]) (by simp [z.packet])
  by_contra! gt
  have win := z.request.2
  have fund : value v b (B b) ≤ value v b {f,y} := by
    rw [z.packet,v_two _ _ z.xy,v_two _ _ fy]
    exact add_le_add_left gt _
  obtain ⟨A,sa,at',ab,weak,_⟩ := s.trial2 (o.clear s) rn z.last.1 z.buyer z.last.1
    path .refl (z.noB s o) gc s.pd gd (packet_pair xc s.pc xn) (packet_pair fc yc fy)
    (fun k hk => (s.paid _ _ hk).trans win.le) (fun k hk => (s.paid _ _ hk).trans fund)
    (by intro w; rw [er,z.packet,mark_two z.xy,mark_two fg,mark_two xn,mark_two fy]; omega)
  refine o.pareto sa ?_ ⟨t,by rwa [at']⟩
  intro i
  by_cases it : i = t
  · rw [it,at']; exact win.le
  by_cases ib : i = b
  · rw [ib,ab]; exact fund
  exact weak _ it ib

omit ep nn no in
theorem cheaper_a (fa : f ∈ B a) : v b f < v b x := by
  obtain ⟨g,fg,ea⟩ := pair_mate z.first.2.2 fa
  exact z.cheaper_path s o a z.first.1 z.separate z.path ea fg

theorem cheaper_j (th : Third ρ a b j P B) (fj : f ∈ B j) :
    v b f < v b x := by
  obtain ⟨g,fg,ej⟩ := pair_mate th.pair fj
  rcases z.third_split ep th with ⟨jd,jt⟩|⟨_,jt⟩
  · obtain ⟨l,m,lm,ea⟩ := card_eq_two.mp z.first.2.2
    obtain ⟨hr,safe⟩ := z.quiet_full ep s o nn no ea lm
    obtain ⟨_,_,_,_,_,_,ld,md⟩ := s.pair_info z.first.1 ea lm
    obtain ⟨fc,gc,_,gh,_⟩ := s.pair_info th.ordinary ej fg
    obtain ⟨xc,yc,_,_,xn,_⟩ := s.pair_info z.last.1 z.packet z.xy
    have fy : f ≠ y := s.no_cross th.jb fj (by simp [z.packet])
    by_contra! gt
    have fund : value v b (B b) ≤ value v b {f,y} := by
      rw [z.packet,v_two _ _ z.xy,v_two _ _ fy]
      exact add_le_add_left gt _
    have donate : value v j (B j) ≤ value v j {h,g} := by
      rw [ej,v_two _ _ fg,v_two _ _ gh.symm]
      exact add_le_add_left ((ep.cut.common _ jd).2 _ fc) _
    have sep : Separated (Edge v ρ B) b b j j :=
      Or.inl (fun reach => th.jb (source_endpoint z.last.2.1 reach))
    apply no
    refine s.fill3 nn (o.clear s) z.first.1 z.last.1 th.ordinary
      z.buyer z.last.1 th.ordinary z.path .refl .refl
      (Or.inl (z.noB s o)) (Or.inl jt) sep hr z.request.2.le fund donate ?_ safe
      (s.safe_pair hr xc s.pc xn) (s.safe_pair hr fc yc fy) (s.safe_pair hr s.peak.1 gc gh.symm)
    intro w
    rw [ea,z.packet,ej,mark_three lm ld md,mark_two xn,mark_two fy,mark_two gh.symm,
      mark_two lm,mark_two z.xy,mark_two fg]
    omega
  · exact z.cheaper_path s o j th.ordinary th.jb jt ej fg

theorem active_bound (g : G) (gc : g ∈ C) : g = y ∨ v b g ≤ v b x := by
  have eb : B b = {y,x} := by rw [z.packet,pair_comm]
  by_cases cc : g = c
  · rw [cc]; exact Or.inr (o.arm_pad s z.last.1 eb z.xy.symm)
  by_cases dd : g = d
  · rw [dd]; exact Or.inr (o.arm_pad s.flip z.last.1 eb z.xy.symm)
  obtain ⟨k,gk⟩ := s.cover cc dd
  obtain ⟨j,th⟩ := z.third ep
  have kp := ep.locate gc gk
  rw [th.all,mem_insert,mem_insert,mem_insert,mem_singleton] at kp
  rcases kp with kr|ka|kb|kj
  · rw [kr,s.fix,mem_singleton] at gk
    rw [gk]; exact Or.inr z.badHolder.le
  · rw [ka] at gk
    exact Or.inr (z.cheaper_a s o gk).le
  · rw [kb,z.packet,mem_insert,mem_singleton] at gk
    rcases gk with gx|gy
    · rw [gx]; exact Or.inr le_rfl
    · exact Or.inl gy
  · rw [kj] at gk
    exact Or.inr (z.cheaper_j ep s o nn no th gk).le

theorem active_top : Top v C b x ∨ Top v C b y := by
  obtain ⟨xc,yc,_⟩ := s.pair_info z.last.1 z.packet z.xy
  rcases le_total (v b y) (v b x) with le|le
  · refine Or.inl ⟨xc,fun g gc => ?_⟩
    rcases z.active_bound ep s o nn no g gc with gy|bound
    · rwa [gy]
    · exact bound
  · refine Or.inr ⟨yc,fun g gc => ?_⟩
    rcases z.active_bound ep s o nn no g gc with gy|bound
    · rw [gy]
    · exact bound.trans le

end ProtectedStop.Stop

/-- The precise output of the residual pivot argument [1704] when x
is the active maximum at B. It is kept separate from the stop data. -/
def PivotWitness (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I)
    (B : I → Finset G) (y : G) (a : I) : Prop :=
  ∃ l ∈ B a, ∃ w, w ≠ ρ ∧ ¬Top v C w h ∧ value v w (B w) < value v w {l,y}

/-- A paid comparison in which only B may lose. Both A and a terminal
buyer gain, and the latter does not share the indicated maximum of B. -/
def Bargain (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I)
    (B : I → Finset G) (a b : I) : Prop :=
  ∃ A e f u g, Deck v C h ρ A e f ∧ u ≠ ρ ∧ u ≠ b ∧
    (∀ i, i ≠ b → value v i (B i) ≤ value v i (A i)) ∧
    value v a (B a) < value v a (A a) ∧ value v u (B u) < value v u (A u) ∧
    Top v C b g ∧ ¬Top v C u g

namespace ProtectedStop.Stop

variable (z : Stop v ρ B h c d x y a b t) (ep : Protected v C D h ρ P B)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)

include z s o

theorem no_cross_b (la : l ∈ B a) (wn : w ≠ ρ)
    (win : value v w (B w) < value v w {l,y}) :
    ¬Walk (Edge v ρ B) b w := by
  intro bw
  obtain ⟨m,lm,ea⟩ := pair_mate z.first.2.2 la
  obtain ⟨lc,mc,_,_,_,_,_,md⟩ := s.pair_info z.first.1 ea lm
  obtain ⟨xc,yc,_,_,xn,_⟩ := s.pair_info z.last.1 z.packet z.xy
  have ly : l ≠ y := s.no_cross z.separate la (by simp [z.packet])
  obtain ⟨A,sa,at',aw,weak,_⟩ := s.trial2 (o.clear s) z.first.1 z.last.1 z.buyer wn
    z.path bw (z.noB s o) mc s.pd md (packet_pair xc s.pc xn) (packet_pair lc yc ly)
    (fun k hk => (s.paid _ _ hk).trans z.request.2.le) (fun k hk => (s.paid _ _ hk).trans win.le)
    (by intro v; rw [ea,z.packet,mark_two z.xy,mark_two lm,mark_two xn,mark_two ly]; omega)
  refine o.pareto sa ?_ ⟨t,by rw [at']; exact z.request.2⟩
  intro i
  by_cases it : i = t
  · rw [it,at']; exact z.request.2.le
  by_cases iw : i = w
  · rw [iw,aw]; exact win.le
  exact weak _ it iw

theorem exchange {Y Z : Finset G} {e f : G} (un : u ≠ ρ)
    (au : Walk (Edge v ρ B) a u) (nb : ¬Walk (Edge v ρ B) b u)
    (ec : e ∈ C) (fc : f ∈ C) (ef : e ≠ f)
    (py : Packet C Y) (pz : Packet C Z)
    (win : value v u (B u) < value v u Y)
    (floor : ∀ k ∈ C, v b k ≤ value v b Z)
    (bal : ∀ w, mark Y w + mark Z w + bit e w + bit f w =
      mark (B a) w + mark (B b) w + bit c w + bit d w)
    (bt : Top v C b g) (unot : ¬Top v C u g) :
    Bargain v C h ρ B a b := by
  obtain ⟨A,sa,ay,_,weak,_,gain,_⟩ := s.trial2 (o.clear s) z.first.1 z.last.1 un z.last.1
    au .refl nb ec fc ef py pz (fun k hk => (s.paid _ _ hk).trans win.le) floor bal
  refine ⟨A,e,f,u,g,sa,un,fun e => nb (by rw [e]),?_,?_,by rwa [ay],bt,unot⟩
  · intro i ib
    by_cases iu : i = u
    · rw [iu,ay]; exact win.le
    exact weak _ iu ib
  · by_cases eq : a = u
    · rw [eq,ay]; exact win
    exact gain eq z.separate

include ep nn no

/-- A priority conflict, including its terminal witness. The only
additional input is the exact [1704] alternative, required when x tops B. -/
theorem bargain (pivot : Top v C b x → PivotWitness v C h ρ B y a) :
    Bargain v C h ρ B a b := by
  obtain ⟨xc,yc,_,_,xn,_,_,yd⟩ := s.pair_info z.last.1 z.packet z.xy
  rcases z.active_top ep s o nn no with tx|ty
  · obtain ⟨l,la,w,wn,low,win⟩ := pivot tx
    have nb := z.no_cross_b s o la wn win
    have au := (z.origins ep s o nn no (ep.outside_of_low low)).resolve_right nb
    obtain ⟨m,lm,ea⟩ := pair_mate z.first.2.2 la
    obtain ⟨lc,mc,_,_,_,_,_,md⟩ := s.pair_info z.first.1 ea lm
    have ly : l ≠ y := s.no_cross z.separate la (by simp [z.packet])
    refine z.exchange s o wn au nb mc s.pd md (packet_pair lc yc ly) (packet_pair xc s.pc xn)
      win (fun k hk => (tx.2 _ hk).trans (in_packet nn _ (by simp))) ?_ tx ?_
    · intro g
      rw [ea,z.packet,mark_two lm,mark_two z.xy,mark_two ly,mark_two xn]
      omega
    · intro ht
      have ow := source_pays z.last.2.1 z.last.1 w wn
      rw [z.packet,v_two _ _ z.xy] at ow
      rw [v_two _ _ ly] at win
      exact win.not_ge ((add_le_add_left (ht.2 _ lc) _).trans ow)
  · obtain ⟨l,m,lm,ea⟩ := card_eq_two.mp z.first.2.2
    obtain ⟨lc,mc,_⟩ := s.pair_info z.first.1 ea lm
    refine z.exchange s o z.buyer z.path (z.noB s o) lc mc lm
      (packet_pair xc s.pc xn) (packet_pair yc s.pd yd) z.request.2
      (fun k hk => (ty.2 _ hk).trans (in_packet nn _ (by simp))) ?_ ty ?_
    · intro g
      rw [ea,z.packet,mark_two lm,mark_two z.xy,mark_two xn,mark_two yd]
      omega
    · intro ht
      have ow := source_pays z.last.2.1 z.last.1 t z.buyer
      have win := z.request.2
      rw [z.packet,v_two _ _ z.xy] at ow
      rw [v_two _ _ xn] at win
      exact win.not_ge ((add_le_add_right (ht.2 _ s.pc) _).trans ow)

theorem order (pr : Priority v C h p) (pivot : Top v C b x → PivotWitness v C h ρ B y a) :
    p b < p a ∧ a ∈ P \ D ∧ b ∈ P \ D := by
  obtain ⟨A,_,_,_,_,sa,_,_,weak,gain,_⟩ := z.bargain ep s o nn no pivot
  have ba : p b < p a := by
    rcases lt_trichotomy (p b) (p a) with e|e|e
    · exact e
    · exact (z.separate (pr.inj e.symm)).elim
    · exact (o.earlier sa e weak gain).elim
  refine ⟨ba,mem_sdiff.mpr ⟨ep.paired z.first.2.2,?_⟩,z.b_out ep⟩
  intro ad
  exact ba.not_ge (pr.high _ _ (ep.cut.common _ ad) (ep.low _ (z.b_out ep))).le

end ProtectedStop.Stop
end
#print axioms ProtectedStop.Stop.quiet_cost
#print axioms ProtectedStop.Stop.active_top
#print axioms ProtectedStop.Stop.bargain
#print axioms ProtectedStop.Stop.order
end EFXNPlusFive.Homogeneous

