import EFXNPlusFive.ProtectedLeafHeads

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

/-- Direct physical return with two stationary replacements and a reserve.
No old price comparison is required at a replaced position. -/
theorem Deck.rest2 (s : Deck v C h ρ B c d)
    (nn : ∀ i g, 0 ≤ v i g) (an : a ≠ ρ) (bn : b ≠ ρ) (ab : a ≠ b)
    {Y Z : Finset G} (F : I → ℝ) (floor : ∀ i g, g ∈ C → v i g ≤ F i)
    (hold : ∀ i, i ≠ ρ → i ≠ a → i ≠ b → F i ≤ value v i (B i))
    (hr : F ρ ≤ value v ρ R) (ha : F a ≤ value v a Y) (hb : F b ≤ value v b Z)
    (bal : ∀ j, mark R j + mark Y j + mark Z j =
      bit h j + mark (B a) j + mark (B b) j + bit c j + bit d j)
    (headR : Safe v F R) (headY : Safe v F Y) (headZ : Safe v F Z) :
    ∃ alloc : OwnerMap I G, IsEFX v alloc := by
  let L := Function.update B a Y
  let H := Function.update L b Z
  let X := Function.update H ρ R
  apply floor_enact X (Equiv.refl I) F
  · intro j
    have v₁ := count_up B a Y j
    have v₂ := count_up L b Z j
    have v₃ := count_up H ρ R j
    change count L j + _ = _ at v₁
    change count H j + _ = _ at v₂
    change count X j + _ = _ at v₃
    have lb : L b = B b := by simp [L,ab.symm]
    have hρ : H ρ = {h} := by simp [H,L,an.symm,bn.symm,s.fix]
    rw [lb] at v₂
    rw [hρ,mark_one] at v₃
    have := s.stock j
    have := bal j
    omega
  · intro i
    by_cases n : i = ρ
    · subst i; simpa [X] using hr
    by_cases ia : i = a
    · subst i; simpa [X,H,L,an,ab] using ha
    by_cases ib : i = b
    · subst i; simpa [X,H,bn] using hb
    simpa [X,H,L,n,ia,ib] using hold i n ia ib
  · intro i
    by_cases n : i = ρ
    · subst i; simpa [X] using headR
    by_cases ia : i = a
    · subst i; simpa [X,H,L,an,ab] using headY
    by_cases ib : i = b
    · subst i; simpa [X,H,bn] using headZ
    simpa [X,H,L,n,ia,ib] using safe_packet_floor nn s.peak.1 floor (s.form i n)


theorem three_heads (i : I) {price : ℝ} (qz : q ≠ z) (qα : q ≠ α) (zα : z ≠ α)
    (one : value v i {q,z} ≤ price) (two : value v i {q,α} ≤ price)
    (three : value v i {z,α} ≤ price) :
    ∀ g ∈ ({q,z,α} : Finset G), value v i (({q,z,α} : Finset G).erase g) ≤ price := by
  intro j hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · simpa [qz,qα] using three
  · simpa [erase_insert_of_ne qz,zα] using two
  · simpa [erase_insert_of_ne qα,erase_insert_of_ne zα] using one

namespace Round

variable (s : Round v C D h ρ M U b a t B c d x y p)
  (rs : Round v C D h ρ M U a b u A e k f g p')
  (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
  (gen : ∀ i, Function.Injective (value v i))
  (all : Rounds v C D h ρ M U)

include s

/- If the actual candidate triple does not cover h at the reserve, it
can itself be given to A. Only B's top and the fixed prices are needed. -/
include nn no in
theorem reserve_guard (tx : Top v C b x) (tq : Top v C a q) (qt : q ∈ T)
    (bal : ∀ j, mark T j + bit x j = mark (B a) j + mark (B b) j)
    (atB : ∀ g ∈ T, value v b (T.erase g) ≤ v b x)
    (fixed : ∀ i, i ≠ ρ → i ≠ a → i ≠ b → ∀ g ∈ T,
      value v i (T.erase g) ≤ value v i (B i)) :
    v ρ h ≤ value v ρ T := by
  by_contra! low
  let F : I → ℝ := fun i =>
    if i = ρ then v ρ h else if i = a then value v a T
    else if i = b then v b x else value v i (B i)
  have floor (i : I) (g : G) (gc : g ∈ C) : v i g ≤ F i := by
    by_cases ir : i = ρ
    · subst i; simpa [F] using s.deck.peak.2 _ gc
    by_cases ia : i = a
    · subst i; simpa [F,s.an] using pay_top nn tq qt _ gc
    by_cases ib : i = b
    · subst i; simpa [F,s.bn,s.ab.symm] using tx.2 _ gc
    simpa [F,ir,ia,ib] using s.deck.paid i _ gc
  have safe : Safe v F T := by
    intro i g gt
    have cmp := v_mono v nn i (erase_subset g T)
    by_cases ir : i = ρ
    · subst i; simpa [F] using cmp.trans low.le
    by_cases ia : i = a
    · subst i; simpa [F,s.an] using cmp
    by_cases ib : i = b
    · subst i; simpa [F,s.bn,s.ab.symm] using atB _ gt
    simpa [F,ir,ia,ib] using fixed _ ir ia ib _ gt
  have xd := s.deck.flip.apart s.stop.request.1
  have hr : F ρ ≤ value v ρ {h,c} := by
    simpa [F] using in_packet nn ρ (show h ∈ ({h,c} : Finset G) by simp)
  have ha : F a ≤ value v a T := by simp [F,s.an]
  have hb : F b ≤ value v b {x,d} := by
    simpa [F,s.bn,s.ab.symm] using in_packet nn b (show x ∈ ({x,d} : Finset G) by simp)
  apply no
  refine s.deck.rest2 nn s.an s.bn s.ab F floor
    (by intro i ir ia ib; simp [F,ir,ia,ib]) hr ha hb ?_
    (safe_packet_floor nn s.deck.peak.1 floor (pair_pkt s.deck.peak.1 s.deck.pc s.deck.ch.symm))
    safe (safe_packet_floor nn s.deck.peak.1 floor (pair_pkt tx.1 s.deck.pd xd))
  intro j
  rw [mark_two s.deck.ch.symm,mark_two xd]
  have := bal j
  omega

theorem leaf_price (tm : t ∉ M) (tx : Top v C b x)
    (two : T.card = 2) (sub : T ⊆ SixPool C M U \ {x,c}) :
    value v b T ≤ v b x := by
  have xc := s.deck.apart s.stop.request.1
  obtain ⟨j,jc,cheap⟩ := s.fixed_test s.stop.path tm s.tn (card_pair xc)
    (pair_subset (s.poolB s.stop.request.1) s.cp) s.stop.request.2 sub two
  exact cheap.le.trans (tx.2 _ jc)

theorem leaf_heads_b (tm : t ∉ M) (tx : Top v C b x)
    (ea : B a = {q,α}) (eb : B b = {x,z}) :
    ∀ j ∈ ({q,z,α} : Finset G),
      value v b (({q,z,α} : Finset G).erase j) ≤ v b x := by
  have xb : x ∈ B b := by simp [eb]
  have zb : z ∈ B b := by simp [eb]
  have qa : q ∈ B a := by simp [ea]
  have aa : α ∈ B a := by simp [ea]
  have qz := s.deck.no_cross s.ab qa zb
  have zα := s.deck.no_cross s.ab.symm zb aa
  have qα := pair_ne s.ab_two ea
  have row (i : G) (ia : i ∈ B a) : i ∈ SixPool C M U \ {x,c} :=
    mem_sdiff.mpr ⟨s.poolA ia,by simp [s.deck.no_cross s.ab ia xb,s.deck.apart ia]⟩
  have zz : z ∈ SixPool C M U \ {x,c} :=
    mem_sdiff.mpr ⟨s.poolB zb,by simp [(pair_ne s.bb_two eb).symm,s.deck.apart zb]⟩
  exact three_heads b qz qα zα
    (s.leaf_price tm tx (card_pair qz) (pair_subset (row _ qa) zz))
    (s.leaf_price tm tx (card_pair qα) (pair_subset (row _ qa) (row _ aa)))
    (s.leaf_price tm tx (card_pair zα) (pair_subset zz (row _ aa)))

include rs nn no gen all in
theorem leaf_heads_fixed (tx : Top v C b x) (tq : Top v C a q)
    (ea : B a = {q,α}) (eb : B b = {x,z}) (ra : A a = {q,z})
    (i : I) (ir : i ≠ ρ) (ia : i ≠ a) (ib : i ≠ b) :
    ∀ j ∈ ({q,z,α} : Finset G),
      value v i (({q,z,α} : Finset G).erase j) ≤ value v i (B i) := by
  have im : i ∉ M := by simp [s.exactly_two nn no gen all,ia,ib]
  have zα := s.deck.no_cross s.ab.symm (show z ∈ B b by simp [eb])
    (show α ∈ B a by simp [ea])
  apply three_heads i (pair_ne rs.bb_two ra) (pair_ne s.ab_two ea) zα
  · rw [← ra,s.common_fixed rs im]
    exact source_pays rs.srcB rs.bn i ir
  · rw [← ea]
    exact source_pays s.srcA s.an i ir
  · exact s.fixed_cross nn no ea eb tx tq ir im

include rs in
theorem leaf_heads_a (tq : Top v C a q)
    (ea : B a = {q,α}) (eb : B b = {x,z}) (ra : A a = {q,z}) :
    ∀ j ∈ ({q,z,α} : Finset G),
      value v a (({q,z,α} : Finset G).erase j) ≤ value v a (A a) := by
  have aa : α ∈ B a := by simp [ea]
  have zα := s.deck.no_cross s.ab.symm (show z ∈ B b by simp [eb]) aa
  have qz := pair_ne rs.bb_two ra
  apply three_heads a qz (pair_ne s.ab_two ea) zα
  · rw [ra]
  · rw [← ea]
    exact rs.first.best s.deck s.first.fixed
  · rw [ra,v_two _ _ zα,v_two _ _ qz,add_comm (v a z)]
    exact add_le_add (tq.2 _ (s.paid_slots s.ab_two aa)) le_rfl

include rs nn no gen all in
theorem leaf_exit (eb : B b = {l,z}) (ra : A a = {q,z}) (lq : l ≠ q)
    (tl : Top v C b l) (tq : Top v C a q) : False := by
  have qa := s.leaf_hold rs gen eb ra lq tq
  have lb := rs.leaf_hold s gen ra eb lq.symm tl
  obtain ⟨α,qα,ea⟩ := pair_mate s.ab_two qa
  have tm := s.buyer_fixed nn no gen all tq qa
  have xl := s.arm_is_top nn no gen tm tl
  subst l
  have zb : z ∈ B b := by simp [eb]
  have aa : α ∈ B a := by simp [ea]
  have zα := s.deck.no_cross s.ab.symm zb aa
  have qz := pair_ne rs.bb_two ra
  have xz := pair_ne s.bb_two eb
  have xc := s.deck.apart s.stop.request.1
  have ce := s.equal_pads rs nn no tm lb ra qa zb
  obtain ⟨at',nb,win⟩ := s.cross_paths rs nn no tm lb ce
  have bal (i : G) : mark {q,z,α} i + bit x i = mark (B a) i + mark (B b) i := by
    rw [ea,eb,mark_three qz qα zα,mark_two qα,mark_two xz]
    omega
  have atB := s.leaf_heads_b tm tl ea eb
  have fixed := s.leaf_heads_fixed rs nn no gen all tl tq ea eb ra
  have hr := s.reserve_guard nn no tl tq (show q ∈ ({q,z,α} : Finset G) by simp)
    bal atB fixed
  apply no
  refine s.transfer_shift rs nn no all s.tn s.td at' nb hr win.le ?_ ?_
    (rs.deck.safe_pair hr tl.1 s.deck.pc xc)
  · intro i
    rw [← rs.six_stock,s.six_stock,mark_two xc]
    have := bal i
    omega
  intro i j hj
  by_cases ir : i = ρ
  · subst i; simpa [cost] using v_mono v nn ρ (erase_subset j ({q,z,α} : Finset G))
  simp [cost,ir]
  by_cases ia : i = a
  · subst i; exact s.leaf_heads_a rs tq ea eb ra j hj
  by_cases ib : i = b
  · subst i; exact (atB _ hj).trans (rs.deck.paid _ _ tl.1)
  have im : i ∉ M := by simp [s.exactly_two nn no gen all,ia,ib]
  rw [← s.common_fixed rs im]
  exact fixed _ ir ia ib _ hj

include rs nn no gen all in
theorem opposite_impossible : False := by
  obtain ⟨l,q,z,eb,ra,lq,cases⟩ := s.overlap rs nn no gen all
  rcases cases with ⟨tl,tq⟩|⟨tl,tz⟩|⟨tz,tq⟩
  · exact s.leaf_exit rs nn no gen all eb ra lq tl tq
  · exact s.centre_exit rs nn no gen all eb ra lq tl tz
  · exact rs.centre_exit s nn no gen all ra eb lq.symm tq tz

end Round

theorem deck_or_live_cycle (s : Deck v C h ρ B c d)
    (cut : Cut v C D h) (nn : ∀ i g, 0 ≤ v i g)
    (hc : C.card = 9) (gen : ∀ i, Function.Injective (value v i)) :
    (∃ alloc : OwnerMap I G, IsEFX v alloc) ∨ LiveCycle v C h ρ := by
  by_cases no : ∃ alloc : OwnerMap I G, IsEFX v alloc
  · exact Or.inl no
  right
  by_contra nc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all,_,s',rs⟩ :=
    opposite_rounds s cut nn no hc gen nc
  exact s'.opposite_impossible rs nn no gen all

end
#print axioms Deck.rest2
#print axioms Round.reserve_guard
#print axioms Round.leaf_exit
#print axioms Round.opposite_impossible
#print axioms deck_or_live_cycle
end EFXNPlusFive.Homogeneous
