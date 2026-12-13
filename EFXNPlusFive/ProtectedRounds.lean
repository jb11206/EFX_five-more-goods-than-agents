import EFXNPlusFive.ProtectedPrefix

/-!
# Six remaining active atoms: the no-entry comparison

A round records the *attained* first-mobile allocation, with its actual
stop and exact residual witness. No mobile choice is presumed fixed under
a change of priority. All mobile-first rounds share the same set of six
physical labels, derived by removing the actual fixed-prefix packets.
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


variable {M : Finset I} {A U : I → Finset G} {e k : G} {p' : I → ℕ}

def SixPool (C : Finset G) (M : Finset I) (U : I → Finset G) : Finset G :=
  C \ (univ \ M).biUnion U

@[simp] theorem mem_sixPool :
    g ∈ SixPool C M U ↔ g ∈ C ∧ ∀ j ∉ M, g ∉ U j := by
  simp [SixPool]

structure Round (v : I → G → ℝ) (C : Finset G) (D : Finset I) (h : G) (ρ : I)
    (M : Finset I) (U : I → Finset G) (b a t : I)
    (B : I → Finset G) (c d x y : G) (p : I → ℕ) : Prop where
  first : First v C h ρ M U b B c d p
  cut : Protected v C D h ρ (chargedRows C B) B
  stop : Stop v ρ B h c d x y a b t
  pivot : Top v C b x → PivotWitness v C h ρ B y a
  other : a ∈ M
  outside : a ∈ chargedRows C B \ D

theorem round_of_first (s : First v C h ρ M U i B c d p)
    (ep : Protected v C D h ρ (chargedRows C B) B)
    (z : Stop v ρ B h c d x y a b t)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (pivot : Top v C b x → PivotWitness v C h ρ B y a) :
    i = b ∧ Round v C D h ρ M U b a t B c d x y p := by
  obtain ⟨ba,ap,bp⟩ := z.order ep s.deck s.opt nn no s.order pivot
  have am := s.mobile (ep.low _ ap) z.first.2.2
  have bm := s.mobile (ep.low _ bp) z.last.2.2
  have ip := ep.paired s.pair
  have io := mem_sdiff.mpr ⟨ip,ep.outside_of_low (s.low _ s.mem)⟩
  rw [ep.exterior ap bp z.separate,mem_insert,mem_singleton] at io
  have ib : i = b := io.resolve_left (fun ia => by
    have bi : b ≠ i := fun he => z.separate (ia.symm.trans he.symm)
    have lt := s.front _ bm bi
    rw [ia] at lt
    exact ba.not_ge lt.le)
  subst i
  exact ⟨rfl,s,ep,z,pivot,am,ap⟩

def Rounds (v : I → G → ℝ) (C : Finset G) (D : Finset I) (h : G) (ρ : I)
    (M : Finset I) (U : I → Finset G) :=
  ∀ i ∈ M, ∃ a t B c d x y p, Round v C D h ρ M U i a t B c d x y p

namespace Round
variable (s : Round v C D h ρ M U b a t B c d x y p)
include s

theorem deck : Deck v C h ρ B c d := s.first.deck
theorem opt : Optimal v C h ρ B p := s.first.opt
theorem clear : Clear (Edge v ρ B) := s.opt.clear s.deck
theorem an : a ≠ ρ := s.stop.first.1
theorem bn : b ≠ ρ := s.stop.last.1
theorem ab : a ≠ b := s.stop.separate
theorem am : a ∈ M := s.other
theorem bm : b ∈ M := s.first.mem
theorem ad : a ∉ D := (mem_sdiff.mp s.outside).2
theorem bd : b ∉ D := (mem_sdiff.mp (s.stop.b_out s.cut)).2
theorem tn : t ≠ ρ := s.stop.buyer
theorem td : t ∉ D := s.stop.t_out s.cut
theorem ab_two : (B a).card = 2 := s.stop.first.2.2
theorem bb_two : (B b).card = 2 := s.stop.last.2.2
theorem srcA : Source v ρ B a := s.stop.first.2.1
theorem srcB : Source v ρ B b := s.stop.last.2.1
theorem noBt : ¬Walk (Edge v ρ B) b t := s.stop.noB s.deck s.opt
theorem ba : p b < p a := s.first.front _ s.am s.ab
theorem exterior : chargedRows C B \ D = {a,b} := s.stop.both s.cut s.ad
theorem outside_mobile (im : i ∈ M) : i ∉ D := s.cut.outside_of_low (s.first.low _ im)
theorem ordinary (im : i ∈ M) : i ≠ ρ := s.first.ordinary im

theorem in_six (im : i ∈ M) (gi : g ∈ B i) (gc : g ∈ C) : g ∈ SixPool C M U := by
  refine mem_sixPool.mpr ⟨gc,?_⟩
  intro j jm gj
  rw [← s.first.fixed _ jm] at gj
  exact jm ((s.deck.distinct gi gj) ▸ im)

theorem paid_slots {i : I} (pair : (B i).card = 2) : B i ⊆ C :=
  mem_chargedRows.mp (s.cut.paired pair)

theorem poolA : B a ⊆ SixPool C M U :=
  fun _ hi => s.in_six s.am hi (s.paid_slots s.ab_two hi)
theorem poolB : B b ⊆ SixPool C M U :=
  fun _ hi => s.in_six s.bm hi (s.paid_slots s.bb_two hi)

theorem free_six {g : G} (gc : g ∈ C) (free : ∀ j, g ∉ B j) : g ∈ SixPool C M U := by
  refine mem_sixPool.mpr ⟨gc,?_⟩
  intro j jm
  rw [← s.first.fixed _ jm]; exact free j

theorem cp : c ∈ SixPool C M U := s.free_six s.deck.pc s.deck.free
theorem dp : d ∈ SixPool C M U := s.free_six s.deck.pd s.deck.flip.free

theorem six_iff (g : G) : g ∈ SixPool C M U ↔ g ∈ B a ∨ g ∈ B b ∨ g = c ∨ g = d := by
  constructor
  · intro gm
    obtain ⟨gc,gout⟩ := mem_sixPool.mp gm
    by_cases cc : g = c
    · exact Or.inr (Or.inr (Or.inl cc))
    by_cases dd : g = d
    · exact Or.inr (Or.inr (Or.inr dd))
    obtain ⟨i,hi⟩ := s.deck.cover cc dd
    have ip := s.cut.locate gc hi
    have im : i ∈ M := by
      by_contra ni
      exact gout _ ni (by rwa [← s.first.fixed _ ni])
    have io := mem_sdiff.mpr ⟨ip,s.outside_mobile im⟩
    rw [s.exterior,mem_insert,mem_singleton] at io
    rcases io with rfl|rfl
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
  · rintro (ga|gb|rfl|rfl)
    · exact s.poolA ga
    · exact s.poolB gb
    · exact s.cp
    · exact s.dp

theorem six_eq (ea : B a = {l,m}) : SixPool C M U = {l,m,x,y,c,d} := by
  ext g
  rw [s.six_iff,ea,s.stop.packet]
  simp [or_assoc]

theorem six_card : (SixPool C M U).card = 6 := by
  obtain ⟨l,m,lm,ea⟩ := card_eq_two.mp s.ab_two
  obtain ⟨_,_,_,_,lc,mc,ld,md⟩ := s.deck.pair_info s.an ea lm
  obtain ⟨_,_,_,_,xc,yc,xd,yd⟩ := s.deck.pair_info s.bn s.stop.packet s.stop.xy
  have lx : l ≠ x := s.deck.no_cross s.ab (by simp [ea]) (by simp [s.stop.packet])
  have ly : l ≠ y := s.deck.no_cross s.ab (by simp [ea]) (by simp [s.stop.packet])
  have mx : m ≠ x := s.deck.no_cross s.ab (by simp [ea]) (by simp [s.stop.packet])
  have my : m ≠ y := s.deck.no_cross s.ab (by simp [ea]) (by simp [s.stop.packet])
  rw [s.six_eq ea]
  simp [lm,lx,ly,lc,ld,mx,my,mc,md,s.stop.xy,xc,yc,xd,yd,s.deck.cd]

theorem six_minus (g : G) : g ∈ SixPool C M U \ B b ↔ g ∈ B a ∨ g = c ∨ g = d := by
  rw [mem_sdiff,s.six_iff]
  constructor
  · rintro ⟨h,nb⟩
    rcases h with h|h|h
    · exact Or.inl h
    · exact (nb h).elim
    · exact Or.inr h
  · intro h
    rcases h with ga|rfl|rfl
    · exact ⟨Or.inl ga,fun gb => s.ab (s.deck.distinct ga gb)⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)),s.deck.free b⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)),s.deck.flip.free b⟩

theorem mobile_seat (im : i ∈ M) (pair : (B i).card = 2) : i = a ∨ i = b := by
  have io := mem_sdiff.mpr ⟨s.cut.paired pair,s.outside_mobile im⟩
  rwa [s.exterior,mem_insert,mem_singleton] at io

theorem no_entry (id : i ∈ D) (wd : w ∉ D) : ¬Walk (Edge v ρ B) i w :=
  s.stop.no_entry s.cut s.ad id wd

variable (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
include nn no

theorem top_in_pair : ∃ z ∈ B b, Top v C b z := by
  rw [s.stop.packet]
  rcases s.stop.active_top s.cut s.deck s.opt nn no with tx|ty
  · exact ⟨x,by simp,tx⟩
  · exact ⟨y,by simp,ty⟩

theorem bargain : Bargain v C h ρ B a b :=
  s.stop.bargain s.cut s.deck s.opt nn no s.pivot

theorem reach (wd : w ∉ D) : Walk (Edge v ρ B) a w ∨ Walk (Edge v ρ B) b w :=
  s.stop.origins s.cut s.deck s.opt nn no wd

omit no in
theorem no_first (im : i ∈ M) (ib : i ≠ b) (top : Top v C i g)
    (pool : g ∈ SixPool C M U) : ¬Walk (Edge v ρ B) b i := by
  intro bi
  have gain := s.first.front i im ib
  have ir := s.ordinary im
  obtain ⟨xc,yc,_,_,xn,_,_,yd⟩ := s.deck.pair_info s.bn s.stop.packet s.stop.xy
  have block (Y : Finset G) {e k : G} (ec : e ∈ C) (kc : k ∈ C) (ek : e ≠ k)
      (pkt : Packet C Y) (gy : g ∈ Y)
      (bal : ∀ w, mark Y w + bit e w + bit k w = mark (B b) w + bit c w + bit d w) :
      False := by
    obtain ⟨A,sa,_,weak,_,better⟩ := s.deck.trial1 s.clear s.bn ir bi ec kc ek pkt
      (fun z hz => (top.2 z hz).trans (in_packet nn _ gy)) bal
    exact s.opt.earlier sa gain weak (better ib.symm)
  rcases (s.six_iff _).mp pool with ga|gb|pad
  · obtain ⟨A,sa,at',_,weak,_,_,better⟩ := s.deck.trial2 s.clear s.an s.bn s.tn ir
      s.stop.path bi s.noBt yc s.deck.pd yd (packet_pair xc s.deck.pc xn)
      (Or.inr ⟨s.ab_two,s.paid_slots s.ab_two⟩)
      (fun z hz => (s.deck.paid _ _ hz).trans s.stop.request.2.le)
      (fun z hz => (top.2 z hz).trans (in_packet nn _ ga))
      (by intro w; rw [s.stop.packet,mark_two s.stop.xy,mark_two xn]; omega)
    have bt : b ≠ t := fun eq => s.noBt (by rw [eq])
    apply s.opt.earlier sa gain _ (better bt ib.symm)
    intro j ji
    by_cases jt : j = t
    · rw [jt,at']; exact s.stop.request.2.le
    exact weak j jt ji
  · exact block (B b) s.deck.pc s.deck.pd s.deck.cd
      (Or.inr ⟨s.bb_two,s.paid_slots s.bb_two⟩) gb (fun _ => rfl)
  · apply block {c,d} xc yc s.stop.xy (packet_pair s.deck.pc s.deck.pd s.deck.cd)
      (by simpa using pad)
    intro w
    rw [s.stop.packet,mark_two s.stop.xy,mark_two s.deck.cd]; omega

theorem no_mobile (all : Rounds v C D h ρ M U)
    (im : i ∈ M) (ib : i ≠ b) : ¬Walk (Edge v ρ B) b i := by
  obtain ⟨_,_,_,_,_,_,_,_,sel⟩ := all i im
  obtain ⟨g,gi,tg⟩ := sel.top_in_pair nn no
  exact s.no_first nn im ib tg (sel.poolB gi)

theorem reach_mobile (all : Rounds v C D h ρ M U)
    (im : i ∈ M) (ib : i ≠ b) : Walk (Edge v ρ B) a i :=
  (s.reach nn no (s.outside_mobile im)).resolve_right (s.no_mobile nn no all im ib)

omit s nn no in
theorem split_four {E : Finset G} (ec : E ⊆ C) (four : E.card = 4)
    (te : T ⊆ E) (two : T.card = 2) :
    ∃ e ∈ C, ∃ f ∈ C, e ≠ f ∧
      ∀ w, mark T w + bit e w + bit f w = mark E w := by
  have diff : (E \ T).card = 2 := by rw [card_sdiff_of_subset te,four,two]
  obtain ⟨e,f,ef,eq⟩ := card_eq_two.mp diff
  have mem (q : G) (hq : q ∈ ({e,f} : Finset G)) : q ∈ C :=
    ec (mem_sdiff.mp (show q ∈ E \ T by rwa [eq])).1
  refine ⟨e,mem _ (by simp),f,mem _ (by simp),ef,?_⟩
  intro w
  rw [add_assoc,← mark_two ef,← eq]
  by_cases wt : w ∈ T
  · simp [mark,wt,te wt]
  · simp [mark,wt]

omit nn no in
theorem rest_stock : ∀ g, mark (SixPool C M U \ B b) g =
    mark (B a) g + bit c g + bit d g := by
  intro g
  have e : SixPool C M U \ B b = insert c (insert d (B a)) := by
    ext x
    rw [s.six_minus]
    simp only [mem_insert]; tauto
  rw [e,mark_insert (by simp [s.deck.cd,s.deck.free a]),mark_insert (s.deck.flip.free a)]
  omega

theorem pays_rest (all : Rounds v C D h ρ M U)
    (im : i ∈ M) (ib : i ≠ b)
    (sub : T ⊆ SixPool C M U \ B b) (two : T.card = 2) :
    value v i T ≤ value v i (B i) := by
  have four : (SixPool C M U \ B b).card = 4 := by
    rw [card_sdiff_of_subset s.poolB,s.six_card,s.bb_two]
  have ec : SixPool C M U \ B b ⊆ C := sdiff_subset.trans sdiff_subset
  obtain ⟨e,ec',f,fc,ef,mark⟩ := split_four ec four sub two
  by_contra! win
  exact s.opt.ban1 s.deck s.an (s.ordinary im) (s.reach_mobile nn no all im ib)
    ec' fc ef (Or.inr ⟨two,sub.trans ec⟩) win (fun x => (mark _).trans (s.rest_stock x))

theorem intersects (gen : ∀ i, Function.Injective (value v i))
    (all : Rounds v C D h ρ M U) {j l : I} {g k : G}
    (r : Round v C D h ρ M U i j l A e k g f p') (ib : i ≠ b) :
    ¬Disjoint (B b) (A i) := by
  intro dis
  have sub : A i ⊆ SixPool C M U \ B b :=
    fun _ hi => mem_sdiff.mpr ⟨r.poolB hi,fun hb => disjoint_left.mp dis hb hi⟩
  have bound := s.pays_rest nn no all r.bm ib sub r.bb_two
  have eq := r.first.best_eq gen s.deck s.first.fixed bound
  have ia := (s.mobile_seat r.bm (by rw [eq,r.bb_two])).resolve_right ib
  subst i
  exact s.first.no_coattain r.first gen (s.bargain nn no) eq

theorem changes_top (gen : ∀ i, Function.Injective (value v i)) :
    ∃ u ∈ M, u ≠ b ∧ ∃ g, Top v C b g ∧ ¬Top v C u g :=
  s.first.distinct_max gen (s.bargain nn no)


/-- A path out of the first mobile position has a physically fixed suffix.
It survives in any other selector with that same fixed prefix; no spare
is assumed to survive, and the starting receipt need not be identical. -/
theorem transfer (all : Rounds v C D h ρ M U)
    (sa : Deck v C h ρ A e k) (fix : Fixed M U A)
    (path : Walk (Edge v ρ B) b w) : Walk (Edge v ρ A) b w := by
  have same {j : I} (bj : Walk (Edge v ρ B) b j) (jb : j ≠ b) : A j = B j := by
    have nj : j ∉ M := fun jm => s.no_mobile nn no all jm jb bj
    exact (fix _ nj).trans (s.first.fixed _ nj).symm
  induction path with
  | refl => exact .refl
  | @tail i j bi edge ih =>
    by_cases eq : j = b
    · subst j; exact .refl
    have aj := same (bi.tail edge) eq
    refine ih.tail ⟨edge.1,edge.2.1,?_⟩
    rw [aj]
    by_cases ib : i = b
    · subst i
      exact (s.first.best sa fix).trans_lt edge.2.2
    · rw [same bi ib]; exact edge.2.2

theorem fixed_endpoint (all : Rounds v C D h ρ M U)
    (path : Walk (Edge v ρ B) b w) (wb : w ≠ b) : w ∉ M :=
  fun wm => s.no_mobile nn no all wm wb path

omit nn no in
theorem quiet_d (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (la : l ∈ B a) (ir : i ≠ ρ) :
    value v i {l,d} ≤ value v i (B i) :=
  s.stop.quiet s.cut s.deck s.opt nn no la ir

end Round
end
#print axioms round_of_first
#print axioms Round.six_card
#print axioms Round.no_mobile
#print axioms Round.pays_rest
#print axioms Round.intersects
#print axioms Round.transfer
end EFXNPlusFive.Homogeneous

