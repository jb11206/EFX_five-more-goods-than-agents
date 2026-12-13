import EFXNPlusFive.ProtectedQuiet

/-! A strict c-request at A. If a path from B is possible, the same
fixed demand can be reached after making every other mobile row first.
Otherwise we force the high origin, then the genuine d request on that
origin, without assuming a three-way path order. -/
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


theorem mark_erase_part {Q H : Finset G} (sub : Q ⊆ H) (g : G) :
    mark (H \ Q) g + mark Q g = mark H g := by
  by_cases gq : g ∈ Q
  · simp [mark,gq,sub gq]
  · simp [mark,gq]

namespace Round
variable (s : Round v C D h ρ M U b a t B c d x y p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
include s

theorem stock (g : G) : mark (SixPool C M U) g =
    mark (B a) g + mark (B b) g + bit c g + bit d g := by
  have := mark_erase_part s.poolB g
  have := s.rest_stock g
  omega

theorem no_self_a (la : l ∈ B a) (wn : w ≠ ρ) (win : value v w (B w) < value v w {l,c}) :
    ¬Walk (Edge v ρ B) a w := by
  obtain ⟨m,lm,ea⟩ := pair_mate s.ab_two la
  exact s.opt.no_self s.deck s.an wn ea lm win

/-- A path from A to a fixed strict buyer excludes every paid pair
in the complement of the new award at the first mobile position. -/
theorem fixed_test (aw : Walk (Edge v ρ B) a w) (wm : w ∉ M) (wn : w ≠ ρ)
    (two : R.card = 2) (rp : R ⊆ SixPool C M U)
    (win : value v w (B w) < value v w R)
    (ts : T ⊆ SixPool C M U \ R) (tc : T.card = 2) :
    ∃ g ∈ C, value v b T < v b g := by
  by_contra! pay
  have four : (SixPool C M U \ R).card = 4 := by
    rw [card_sdiff_of_subset rp,s.six_card,two]
  have rc : SixPool C M U \ R ⊆ C := sdiff_subset.trans sdiff_subset
  obtain ⟨e,ec,f,fc,ef,split⟩ := split_four rc four ts tc
  have wb : w ≠ b := fun e => wm (e.symm ▸ s.bm)
  have nr : ¬Walk (Edge v ρ B) a b := fun ab => s.ab (source_only s.srcB ab)
  obtain ⟨A,sa,_,ary,loss,_⟩ := s.deck.trial2 s.clear s.bn s.an s.bn wn
    .refl aw nr ec fc ef (Or.inr ⟨tc,ts.trans rc⟩) (Or.inr ⟨two,rp.trans sdiff_subset⟩)
    pay (fun g hg => (s.deck.paid _ _ hg).trans win.le)
    (by intro g; have := split g; have := mark_erase_part rp g; have := s.stock g; omega)
  refine s.opt.earlier sa (s.first.early _ wm _ s.bm) ?_ (by rwa [ary])
  intro i ib
  by_cases iw : i = w
  · rw [iw,ary]; exact win.le
  exact loss _ ib iw

include nn no

theorem buyer_not_first (la : l ∈ B a) (win : value v w (B w) < value v w {l,c}) :
    w ≠ b := by
  intro wb
  subst w
  have lx := s.stop.cheaper_a s.deck s.opt la
  have cy := s.opt.arm_pad s.deck s.bn s.stop.packet s.stop.xy
  rw [s.stop.packet,v_two _ _ s.stop.xy,v_two _ _ (s.deck.apart la)] at win
  exact win.not_ge (add_le_add lx.le cy)

theorem from_b (all : Rounds v C D h ρ M U)
    (la : l ∈ B a) (wn : w ≠ ρ) (win : value v w (B w) < value v w {l,c})
    (bw : Walk (Edge v ρ B) b w) (im : i ∈ M) (ib : i ≠ b)
    (ts : T ⊆ SixPool C M U \ {l,c}) (tc : T.card = 2) :
    ∃ g ∈ C, value v i T < v i g := by
  have wm := s.fixed_endpoint nn no all bw (s.buyer_not_first nn no la win)
  obtain ⟨j,u,A,e,f,q,r,p',m⟩ := all i im
  have path := (m.reach_mobile nn no all s.bm ib.symm).trans
    (s.transfer nn no all m.deck m.first.fixed bw)
  have same : A w = B w := (m.first.fixed w wm).trans (s.first.fixed w wm).symm
  have sub : ({l,c} : Finset G) ⊆ SixPool C M U :=
    insert_subset (s.poolA la) (singleton_subset_iff.mpr s.cp)
  exact m.fixed_test path wm wn (card_pair (s.deck.apart la)) sub (by rwa [same]) ts tc

theorem high_origin (la : l ∈ B a) (wn : w ≠ ρ)
    (win : value v w (B w) < value v w {l,c}) (nb : ¬Walk (Edge v ρ B) b w) :
    w ∈ D ∧ ∃ r ∈ D, PairSource v ρ B r ∧ Walk (Edge v ρ B) r w ∧ Mixed v ρ B d b r := by
  have na := s.no_self_a la wn win
  have wd : w ∈ D := by
    by_contra nd
    exact nb ((s.reach nn no nd).resolve_left na)
  have hw := (s.cut.cut.common _ wd).2 _ (s.paid_slots s.ab_two la)
  refine ⟨wd,?_⟩
  obtain ⟨r,rn,src,rw'⟩ := ordinary_origin s.clear wn
  have pair : (B r).card = 2 := by
    rcases s.deck.form r rn with ⟨q,_,qr⟩|⟨two,_⟩
    · obtain ⟨m,lm,ea⟩ := pair_mate s.ab_two la
      exact (hw.not_gt (s.opt.bare_mixed s.deck nn no rn src qr s.an ea lm wn rw' win).1).elim
    · exact two
  have rs : PairSource v ρ B r := ⟨rn,src,pair⟩
  have rd : r ∈ D := by
    by_contra nd
    have out := mem_sdiff.mpr ⟨s.cut.paired pair,nd⟩
    rw [s.exterior,mem_insert,mem_singleton] at out
    rcases out with ra|rb
    · exact na (ra ▸ rw')
    · exact nb (rb ▸ rw')
  have da : Mixed v ρ B c r a := ⟨rs,s.stop.first,l,w,wn,rw',la,win⟩
  have good : Good v ρ B h c r :=
    Or.inr ⟨a,l,w,s.stop.first,wn,rw',⟨la,win⟩,Or.inl hw⟩
  obtain ⟨u,ur⟩ := good_predecessor s.deck.flip s.opt nn no rs good
  have ua : u ≠ a := fun e => no_opposite s.deck s.opt da (e ▸ ur)
  have uu : u ≠ r := fun e => no_mixed_self s.deck.flip s.opt r (e ▸ ur)
  have ud : u ∉ D := by
    intro ud
    obtain ⟨j,_,_,_,_,eq⟩ := s.cut.interior
    have rp := mem_inter.mpr ⟨s.cut.paired pair,rd⟩
    have up := mem_inter.mpr ⟨s.cut.paired ur.1.2.2,ud⟩
    rw [eq,mem_insert,mem_singleton] at rp up
    exact uu ((up.resolve_left ur.1.1).trans (rp.resolve_left rn).symm)
  have out := mem_sdiff.mpr ⟨s.cut.paired ur.1.2.2,ud⟩
  rw [s.exterior,mem_insert,mem_singleton] at out
  have ub := out.resolve_left ua
  exact ⟨r,rd,rs,rw',ub ▸ ur⟩

/-- Two short high-origin tests suffice: m+d by two paths, and the
whole first pair by three paths. The gain at w is earlier than mobile i. -/
theorem from_high (all : Rounds v C D h ρ M U)
    (ea : B a = {l,m}) (lm : l ≠ m) (wn : w ≠ ρ)
    (win : value v w (B w) < value v w {l,c}) (nb : ¬Walk (Edge v ρ B) b w)
    (im : i ∈ M) (ib : i ≠ b) :
    (∃ g ∈ C, value v i {m,d} < v i g) ∧
    (∃ g ∈ C, value v i (B b) < v i g) := by
  have la : l ∈ B a := by simp [ea]
  obtain ⟨wd,r,rd,rs,rw',mix⟩ := s.high_origin nn no la wn win nb
  obtain ⟨_,_,f,u,un,bu,fu,win'⟩ := mix
  obtain ⟨g,fg,er⟩ := pair_mate rs.2.2 fu
  obtain ⟨fc,gc,_,_,_,_,fd,_⟩ := s.deck.pair_info rs.1 er fg
  obtain ⟨lc,mc,_,_,ln,_,_,md⟩ := s.deck.pair_info s.an ea lm
  have path := s.reach_mobile nn no all im ib
  have ri := s.no_entry rd (s.outside_mobile im)
  have bi := s.no_mobile nn no all im ib
  have wm := s.first.high (s.cut.cut.common _ wd)
  have prior := s.first.early _ wm _ im
  have mg : m ≠ g := s.deck.no_cross (show a ≠ r from fun e => s.ad (e.symm ▸ rd))
    (by simp [ea]) (by simp [er])
  have iy := s.ordinary im
  constructor
  · by_contra! fund
    obtain ⟨A,sa,_,aw,weak,_⟩ := s.deck.trial2 s.clear s.an rs.1 iy wn
      path rw' ri fc gc fg (packet_pair mc s.deck.pd md) (packet_pair lc s.deck.pc ln)
      fund (fun q hq => (s.deck.paid _ _ hq).trans win.le)
      (by intro z; rw [ea,er,mark_two md,mark_two ln,mark_two lm,mark_two fg]; omega)
    refine s.opt.earlier sa prior ?_ (by rwa [aw])
    intro k ki
    by_cases kw : k = w
    · rw [kw,aw]; exact win.le
    exact weak k ki kw
  · by_contra! fund
    obtain ⟨A,sa,_,aw,au,weak,_⟩ := s.deck.trial3 s.clear s.an rs.1 s.bn iy wn un
      path rw' bu (.inl ri) (.inl bi) (.inl nb) mc gc mg
      (Or.inr ⟨s.bb_two,s.paid_slots s.bb_two⟩) (packet_pair lc s.deck.pc ln)
      (packet_pair fc s.deck.pd fd) fund
      (fun q hq => (s.deck.paid _ _ hq).trans win.le)
      (fun q hq => (s.deck.paid _ _ hq).trans win'.le)
      (by intro z; rw [ea,er,mark_two ln,mark_two fd,mark_two lm,mark_two fg]; omega)
    refine s.opt.earlier sa prior ?_ (by rwa [aw])
    intro k ki
    by_cases kw : k = w
    · rw [kw,aw]; exact win.le
    by_cases ku : k = u
    · rw [ku,au]; exact win'.le
    exact weak k ki kw ku

theorem disputed_prices (all : Rounds v C D h ρ M U)
    (ea : B a = {l,m}) (lm : l ≠ m) (wn : w ≠ ρ)
    (win : value v w (B w) < value v w {l,c})
    (im : i ∈ M) (ib : i ≠ b) :
    (∃ g ∈ C, value v i {m,d} < v i g) ∧
    (∃ g ∈ C, value v i (B b) < v i g) := by
  by_cases bw : Walk (Edge v ρ B) b w
  · have la : l ∈ B a := by simp [ea]
    have ma : m ∈ B a := by simp [ea]
    have md := s.deck.flip.apart ma
    have ld := s.deck.flip.apart la
    have mc := s.deck.apart ma
    have sub : ({m,d} : Finset G) ⊆ SixPool C M U \ {l,c} := by
      refine insert_subset (mem_sdiff.mpr ⟨s.poolA ma,?_⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨s.dp,?_⟩))
      · simp [lm.symm,mc]
      · simp [ld.symm,s.deck.cd.symm]
    have subB : B b ⊆ SixPool C M U \ {l,c} := by
      intro x xb
      refine mem_sdiff.mpr ⟨s.poolB xb,?_⟩
      simp [s.deck.no_cross s.ab.symm xb la,s.deck.apart xb]
    exact ⟨s.from_b nn no all la wn win bw im ib sub (card_pair md),
      s.from_b nn no all la wn win bw im ib subB s.bb_two⟩
  · exact s.from_high nn no all ea lm wn win bw im ib

theorem disputed_top (all : Rounds v C D h ρ M U)
    (ea : B a = {l,m}) (lm : l ≠ m) (wn : w ≠ ρ)
    (win : value v w (B w) < value v w {l,c})
    (im : i ∈ M) (ib : i ≠ b)
    (top : Top v C i g) (pool : g ∈ SixPool C M U) :
    (g = l ∨ g = c) ∧ g ∉ B b ∧ value v i {m,d} < v i g ∧ value v i (B b) < v i g := by
  obtain ⟨⟨u,uc,hu⟩,⟨r,rc,hr⟩⟩ := s.disputed_prices nn no all ea lm wn win im ib
  have small := hu.trans_le (top.2 _ uc)
  have cheap := hr.trans_le (top.2 _ rc)
  have nb : g ∉ B b := fun gb => cheap.not_ge (in_packet nn i gb)
  refine ⟨?_,nb,small,cheap⟩
  have notin : g ∉ ({m,d} : Finset G) := fun mem => small.not_ge (in_packet nn i mem)
  have known := (s.six_minus g).mp (mem_sdiff.mpr ⟨pool,nb⟩)
  rw [ea,mem_insert,mem_singleton] at known
  simp only [mem_insert,mem_singleton] at notin
  tauto

/-- Every first row sees either a quiet situation in which *all* other
mobile tops are in its best pair, or a genuine request excluding *all*
such tops and confining them to the same two physical atoms. -/
theorem dichotomy (all : Rounds v C D h ρ M U) :
    (Quiet v ρ B a c ∧ ∀ i ∈ M, i ≠ b → ∀ g ∈ SixPool C M U, Top v C i g → g ∈ B b) ∨
    (∃ l m w, B a = {l,m} ∧ l ≠ m ∧ w ≠ ρ ∧ value v w (B w) < value v w {l,c} ∧
      ∀ i ∈ M, i ≠ b → ∀ g ∈ SixPool C M U, Top v C i g →
        (g = l ∨ g = c) ∧ g ∉ B b ∧ value v i {m,d} < v i g ∧ value v i (B b) < v i g) := by
  by_cases quiet : Quiet v ρ B a c
  · exact Or.inl ⟨quiet,fun i im ib g pool ht => s.quiet_top nn no all quiet im ib ht pool⟩
  · unfold Quiet at quiet
    push Not at quiet
    obtain ⟨l,la,w,wn,win⟩ := quiet
    obtain ⟨m,lm,ea⟩ := pair_mate s.ab_two la
    exact Or.inr ⟨l,m,w,ea,lm,wn,win,fun i im ib g pool ht =>
      s.disputed_top nn no all ea lm wn win im ib ht pool⟩

end Round
end
#print axioms Round.fixed_test
#print axioms Round.high_origin
#print axioms Round.disputed_prices
#print axioms Round.dichotomy
end EFXNPlusFive.Homogeneous

