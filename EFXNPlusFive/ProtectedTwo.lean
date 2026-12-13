import EFXNPlusFive.ProtectedDispute

/-!
# The common mobile prefix leaves exactly two rows

No classification of intersecting families is required. A quiet round
would put every top in two positions; a third row sharing either top is
then forced to have that same best pair. In the disputed case the old
receipt of each other mobile row pays every pair off the first pair,
so the best-pair comparison itself gives the nonspoke price bounds.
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


theorem top_unique (gen : ∀ i, Function.Injective (value v i))
    (a : Top v C i f) (b : Top v C i g) : f = g := by
  apply singleton_inj.mp
  apply gen i
  rw [v_one,v_one]
  exact le_antisymm (b.2 _ a.1) (a.2 _ b.1)

theorem two_of_mem {Q : Finset G} (two : Q.card = 2) (fa : f ∈ Q) (ga : g ∈ Q)
    (fg : f ≠ g) : Q = {f,g} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset fa (singleton_subset_iff.mpr ga))
    (by rw [two,card_pair fg])

theorem third_mem (large : 3 ≤ M.card) (i j : I) :
    ∃ k ∈ M, k ≠ i ∧ k ≠ j := by
  have ct : ({i,j} : Finset I).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨k,km,nk⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset I).card < M.card by omega)
  exact ⟨k,km,by simpa using nk⟩

namespace Round
variable (s : Round v C D h ρ M U b a t B c d x y p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (gen : ∀ i, Function.Injective (value v i)) (all : Rounds v C D h ρ M U)

include s nn no all

theorem quiet_of_shared (im : i ∈ M) (ib : i ≠ b) (it : Top v C i g) (gb : g ∈ B b) :
    Quiet v ρ B a c := by
  rcases s.dichotomy nn no all with ⟨q,_⟩|⟨_,_,_,_,_,_,_,ds⟩
  · exact q
  · exact ((ds i im ib g (s.poolB gb) it).2.1 gb).elim

theorem disputed (nq : ¬Quiet v ρ B a c)
    (im : i ∈ M) (ib : i ≠ b) (it : Top v C i g) (pool : g ∈ SixPool C M U) :
    g ∉ B b ∧ value v i (B b) < v i g := by
  rcases s.dichotomy nn no all with ⟨q,_⟩|⟨_,_,_,_,_,_,_,ds⟩
  · exact (nq q).elim
  · obtain ⟨_,ng,_,less⟩ := ds i im ib g pool it
    exact ⟨ng,less⟩

include gen

theorem top_in_six (im : i ∈ M) (top : Top v C i f) : f ∈ SixPool C M U := by
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := all i im
  obtain ⟨g,gb,gt⟩ := r.top_in_pair nn no
  rw [top_unique gen top gt]; exact r.poolB gb

theorem large_disputed (large : 3 ≤ M.card) : ¬Quiet v ρ B a c := by
  intro q
  obtain ⟨i,im,ib,f,tf,nt⟩ := s.changes_top nn no gen
  obtain ⟨_,_,_,_,_,_,_,_,ri⟩ := all i im
  obtain ⟨g,gi,tg⟩ := ri.top_in_pair nn no
  have fg : f ≠ g := fun eq => nt (eq.symm ▸ tg)
  have fp := s.top_in_six nn no gen all s.bm tf
  have gp := ri.poolB gi
  have fb : f ∈ B b := by
    obtain ⟨z,zb,tz⟩ := s.top_in_pair nn no
    rwa [top_unique gen tf tz]
  have gb := s.quiet_top nn no all q im ib tg gp
  have eb := two_of_mem s.bb_two fb gb fg
  obtain ⟨j,jm,jb,ji⟩ := third_mem large b i
  obtain ⟨_,_,_,_,_,_,_,_,rj⟩ := all j jm
  obtain ⟨z,zj,tz⟩ := rj.top_in_pair nn no
  have zb := s.quiet_top nn no all q jm jb tz (rj.poolB zj)
  rw [eb,mem_insert,mem_singleton] at zb
  have qj := show Quiet v ρ _ _ _ from by
    rcases zb with zf|zg
    · exact rj.quiet_of_shared nn no all s.bm jb.symm tf (zf ▸ zj)
    · exact rj.quiet_of_shared nn no all im ji.symm tg (zg ▸ zj)
  have fj := rj.quiet_top nn no all qj s.bm jb.symm tf fp
  have gj := rj.quiet_top nn no all qj im ji.symm tg gp
  have ej := two_of_mem rj.bb_two fj gj fg
  exact s.first.best_distinct rj.first gen jb.symm s.srcB (eb.trans ej.symm)

theorem other_spokes (large : 3 ≤ M.card)
    (ea : B a = {l,m}) (lm : l ≠ m)
    (wn : w ≠ ρ) (win : value v w (B w) < value v w {l,c}) :
    (∃ i ∈ M, i ≠ b ∧ Top v C i l) ∧ (∃ j ∈ M, j ≠ b ∧ Top v C j c) := by
  obtain ⟨j,jm,jb,ja⟩ := third_mem large b a
  obtain ⟨_,_,_,_,_,_,_,_,ra⟩ := all a s.am
  obtain ⟨_,_,_,_,_,_,_,_,rj⟩ := all j jm
  obtain ⟨f,fa,tf⟩ := ra.top_in_pair nn no
  obtain ⟨g,gj,tg⟩ := rj.top_in_pair nn no
  have nfa := (ra.disputed nn no all (ra.large_disputed nn no gen all large)
    jm ja tg (rj.poolB gj)).1
  have fg : f ≠ g := fun e => nfa (e ▸ fa)
  have fa' := (s.disputed_top nn no all ea lm wn win s.am s.ab tf (ra.poolB fa)).1
  have gj' := (s.disputed_top nn no all ea lm wn win jm jb tg (rj.poolB gj)).1
  rcases fa' with fl|fc
  · have gc := gj'.resolve_left (fun gl => fg (fl.trans gl.symm))
    exact ⟨⟨a,s.am,s.ab,fl ▸ tf⟩,⟨j,jm,jb,gc ▸ tg⟩⟩
  · have gl := gj'.resolve_right (fun gc => fg (fc.trans gc.symm))
    exact ⟨⟨j,jm,jb,gl ▸ tg⟩,⟨a,s.am,s.ab,fc ▸ tf⟩⟩

theorem same_centre (large : 3 ≤ M.card) {r u : I} {g g' z : G}
    (btop : Top v C b f) (fb : B b = {f,z}) (it : Top v C i g) (ib : i ≠ b)
    (sel : Round v C D h ρ M U i r u A e k g' n p') :
    A i = {g,z} := by
  have nq := sel.large_disputed nn no gen all large
  have tx := (sel.disputed nn no all nq s.bm ib.symm btop
    (s.poolB (by simp [fb]))).1
  have ng := (s.disputed nn no all (s.large_disputed nn no gen all large) sel.bm ib it
    (s.top_in_six nn no gen all sel.bm it)).1
  have gm : g ∈ A i := by
    obtain ⟨q,qi,qt⟩ := sel.top_in_pair nn no
    rw [top_unique gen it qt]; exact qi
  have zm : z ∈ A i := by
    by_contra nz
    apply s.intersects nn no gen all sel ib
    apply disjoint_left.mpr
    intro w wb wi
    rw [fb,mem_insert,mem_singleton] at wb
    rcases wb with wf|wz
    · exact tx (wf ▸ wi)
    · exact nz (wz ▸ wi)
  exact two_of_mem sel.bb_two gm zm (fun gz => ng (by simp [fb,gz]))

omit gen in
/-- If the other top is c, the two nonspokes m,d are each no dearer
than z.  The attainable best price bounds the old receipt, which in
turn buys both c+m and c+d by the already proved complement test. -/
theorem centre_price {r u : I} {g g' z : G}
    (sel : Round v C D h ρ M U i r u A e k g g' p')
    (ib : i ≠ b) (cz : A i = {c,z}) (la : l ∈ B a) :
    v i l ≤ v i z ∧ v i d ≤ v i z := by
  have cz' := pair_ne sel.bb_two cz
  have cl := (s.deck.apart la).symm
  have best := sel.first.best s.deck s.first.fixed
  rw [cz,v_two _ _ cz'] at best
  have cin := (s.six_minus c).mpr (Or.inr (Or.inl rfl))
  have din := (s.six_minus d).mpr (Or.inr (Or.inr rfl))
  have lin := (s.six_minus l).mpr (Or.inl la)
  have hl := (s.pays_rest nn no all sel.bm ib
    (insert_subset cin (singleton_subset_iff.mpr lin)) (card_pair cl)).trans best
  have hd := (s.pays_rest nn no all sel.bm ib
    (insert_subset cin (singleton_subset_iff.mpr din)) (card_pair s.deck.cd)).trans best
  rw [v_two _ _ cl] at hl
  rw [v_two _ _ s.deck.cd] at hd
  constructor <;> linarith

/-- The sole remount needed to exclude three or more mobile rows.
The endpoint k gets h+c rather than its old receipt and must separately
pay all three heads of l+m+d. -/
theorem three_exit (large : 3 ≤ M.card) : False := by
  have nq := s.large_disputed nn no gen all large
  unfold Quiet at nq
  push Not at nq
  obtain ⟨l,la,w,wn,win⟩ := nq
  obtain ⟨m,lm,ea⟩ := pair_mate s.ab_two la
  obtain ⟨⟨j,jm,jb,jt⟩,⟨i,im,ib,it⟩⟩ := s.other_spokes nn no gen all large ea lm wn win
  obtain ⟨_,_,_,_,_,_,_,_,sj⟩ := all j jm
  obtain ⟨_,_,_,_,_,_,_,_,si⟩ := all i im
  obtain ⟨f,fb,bt⟩ := s.top_in_pair nn no
  obtain ⟨z,fz,eb⟩ := pair_mate s.bb_two fb
  have ej := s.same_centre nn no gen all large bt eb jt jb sj
  have ei := s.same_centre nn no gen all large bt eb it ib si
  have nc : c ≠ l := (s.deck.apart la).symm
  have ij : i ≠ j := fun e => nc (top_unique gen (e ▸ it : Top v C j c) jt)
  have lz := pair_ne sj.bb_two ej
  have cheap := (sj.disputed nn no all (sj.large_disputed nn no gen all large)
    im ij it s.cp).2
  rw [ej,v_two _ _ lz] at cheap
  have ma : m ∈ B a := by simp [ea]
  obtain ⟨mz,dz⟩ := s.centre_price nn no all si ib ei ma
  have mdcheap := (s.disputed_top nn no all ea lm wn win im ib it s.cp).2.2.1
  have late := s.reach_mobile nn no all im ib
  obtain ⟨hr,safe⟩ := s.stop.quiet_full s.cut s.deck s.opt nn no ea lm
  have ld := s.deck.flip.apart la
  have md := s.deck.flip.apart ma
  have cover : v i c ≤ value v i {h,c} := in_packet nn _ (by simp)
  apply no
  refine s.deck.final1 nn s.clear s.an (s.ordinary im) late hr
    (fun g hg => (it.2 g hg).trans cover) ?_ safe
    (s.deck.safe_pair hr s.deck.peak.1 s.deck.pc s.deck.ch.symm) ?_
  · intro g
    rw [ea,mark_three lm ld md,mark_two lm,mark_two s.deck.ch.symm]
    omega
  · intro g hg
    apply le_trans _ cover
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with gl|gm|gd
    · rw [gl,erase_insert (by simp [lm,ld])]
      exact mdcheap.le
    · rw [gm,erase_insert_of_ne lm,erase_insert (by simp [md]),v_two _ _ ld]
      exact (add_le_add_right dz _).trans cheap.le
    · have hle : value v i {l,m} ≤ v i c := by
        rw [v_two _ _ lm]; exact (add_le_add_right mz _).trans cheap.le
      simpa [gd,erase_insert_of_ne ld,erase_insert_of_ne md] using hle

theorem exactly_two : M = {a,b} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset s.am (singleton_subset_iff.mpr s.bm))
  rw [card_pair s.ab]
  exact le_of_not_gt fun gt => s.three_exit nn no gen all gt

end Round
end
#print axioms Round.large_disputed
#print axioms Round.same_centre
#print axioms Round.centre_price
#print axioms Round.three_exit
#print axioms Round.exactly_two
end EFXNPlusFive.Homogeneous

