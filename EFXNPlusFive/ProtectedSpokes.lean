import EFXNPlusFive.ProtectedTransfer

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

theorem atom_eq (gen : ∀ i, Function.Injective (value v i))
    (eq : v i f = v i g) : f = g := by
  apply singleton_inj.mp
  apply gen i
  rw [v_one,v_one,eq]

theorem pair_subset {E : Finset G} (fE : f ∈ E) (gE : g ∈ E) : ({f,g} : Finset G) ⊆ E :=
  insert_subset fE (singleton_subset_iff.mpr gE)

theorem pay_top (nn : ∀ i g, 0 ≤ v i g) (it : Top v C i x) (xt : x ∈ T) :
    ∀ g ∈ C, v i g ≤ value v i T :=
  fun _ gc => (it.2 _ gc).trans (in_packet nn _ xt)

theorem pair_pkt (xc : x ∈ C) (yc : y ∈ C) (xy : x ≠ y) :
    Packet C {x,y} :=
  Or.inr ⟨card_pair xy,pair_subset xc yc⟩

namespace Round

variable (s : Round v C D h ρ M U b a t B c d x y p)
  (rs : Round v C D h ρ M U a b u A e k f g p')
  (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
  (gen : ∀ i, Function.Injective (value v i))
  (all : Rounds v C D h ρ M U)

include s rs nn no gen all in
theorem overlap :
    ∃ l q z, B b = {l,z} ∧ A a = {q,z} ∧ l ≠ q ∧
      ((Top v C b l ∧ Top v C a q) ∨
       (Top v C b l ∧ Top v C a z) ∨ (Top v C b z ∧ Top v C a q)) := by
  obtain ⟨z,hb,ha⟩ := not_disjoint_iff.mp (s.intersects nn no gen all rs s.ab)
  obtain ⟨l,_,eb⟩ := pair_mate s.bb_two hb
  obtain ⟨q,_,ea⟩ := pair_mate rs.bb_two ha
  rw [pair_comm] at eb ea
  have lq : l ≠ q := fun eq =>
    s.first.best_distinct rs.first gen s.ab.symm s.srcB (by rw [eb,ea,eq])
  refine ⟨l,q,z,eb,ea,lq,?_⟩
  obtain ⟨lb,bl,bt⟩ := s.top_in_pair nn no
  obtain ⟨qa,aq,at'⟩ := rs.top_in_pair nn no
  rw [eb,mem_insert,mem_singleton] at bl
  rw [ea,mem_insert,mem_singleton] at aq
  rcases bl with rfl | rfl <;> rcases aq with rfl | rfl
  · exact Or.inl ⟨bt,at'⟩
  · exact Or.inr (Or.inl ⟨bt,at'⟩)
  · exact Or.inr (Or.inr ⟨bt,at'⟩)
  obtain ⟨j,jm,jb,rp,rb,nj⟩ := s.changes_top nn no gen
  rw [s.exactly_two nn no gen all,mem_insert,mem_singleton] at jm
  rw [jm.resolve_right jb,top_unique gen rb bt] at nj
  exact (nj at').elim

include s gen in
theorem holds_if (qt : q ∈ SixPool C M U) (nq : q ∉ B b)
    (ge : ∀ j ∈ B a, v a j ≤ v a q) : q ∈ B a := by
  obtain ⟨m,l,ml,ea⟩ := card_eq_two.mp s.ab_two
  have la : l ∈ B a := by simp [ea]
  rcases (s.six_minus q).mp (mem_sdiff.mpr ⟨qt,nq⟩) with qa|rfl|rfl
  · exact qa
  · have eq := atom_eq gen (le_antisymm (ge l la) (s.opt.arm_pad s.deck s.an ea ml))
    exact eq ▸ la
  · have eq := atom_eq gen (le_antisymm (ge l la) (s.opt.arm_pad s.deck.flip s.an ea ml))
    exact eq ▸ la

include s rs gen in
theorem leaf_hold (eb : B b = {l,z}) (ea : A a = {q,z}) (lq : l ≠ q)
    (tq : Top v C a q) : q ∈ B a := by
  have qz := pair_ne rs.bb_two ea
  exact s.holds_if gen (rs.poolB (by simp [ea])) (by simp [eb,lq.symm,qz])
    (fun _ la => tq.2 _ (s.paid_slots s.ab_two la))

include s rs nn in
theorem centre_ge (eb : B b = {l,z}) (ea : A a = {q,z})
    (tl : Top v C b l) (tz : Top v C a z) (ma : m ∈ B a) : v a m ≤ v a q := by
  obtain ⟨n,mn,em⟩ := pair_mate s.ab_two ma
  have na : n ∈ B a := by simp [em]
  have zm := s.deck.no_cross s.ab.symm (show z ∈ B b by simp [eb]) ma
  have ln := s.deck.no_cross s.ab.symm (show l ∈ B b by simp [eb]) na
  obtain ⟨H,dH,Ha,_,weak,_⟩ := s.deck.trial2 s.clear s.an s.bn s.an s.bn
    (show Walk (Edge v ρ B) a a from .refl) (show Walk (Edge v ρ B) b b from .refl)
    (fun ba => s.ab.symm (source_only s.srcA ba)) s.deck.pc s.deck.pd s.deck.cd
    (pair_pkt tz.1 (s.paid_slots s.ab_two ma) zm)
    (pair_pkt tl.1 (s.paid_slots s.ab_two na) ln)
    (pay_top nn tz (by simp)) (pay_top nn tl (by simp))
    (by intro i; rw [em,eb,mark_two mn,mark_two (pair_ne s.bb_two eb),
      mark_two zm,mark_two ln]; omega)
  have cmp : value v a (H a) ≤ value v a (A a) := by
    apply rs.opt _ _ _ dH
    intro i ia
    have ni : i ∉ M := by
      intro im
      have ne : i ≠ a := fun he => ia.ne (congrArg p' he)
      exact (rs.first.front _ im ne).not_ge ia.le
    rw [rs.common_fixed s ni]
    exact weak i (fun he => ni (he.symm ▸ s.am)) (fun he => ni (he.symm ▸ s.bm))
  rw [Ha,ea,v_two _ _ zm,v_two _ _ (pair_ne rs.bb_two ea)] at cmp
  linarith

include s rs nn gen in
theorem centre_hold (eb : B b = {l,z}) (ea : A a = {q,z}) (lq : l ≠ q)
    (tl : Top v C b l) (tz : Top v C a z) : q ∈ B a := by
  have qz := pair_ne rs.bb_two ea
  exact s.holds_if gen (rs.poolB (by simp [ea])) (by simp [eb,lq.symm,qz])
    (fun _ ma => s.centre_ge rs nn eb ea tl tz ma)

include s nn no gen all in
theorem buyer_fixed (tq : Top v C a q) (qa : q ∈ B a) : t ∉ M := by
  intro tm
  rw [s.exactly_two nn no gen all,mem_insert,mem_singleton] at tm
  rcases tm with ta|tb
  · obtain ⟨m,qm,ea⟩ := pair_mate s.ab_two qa
    have xc := s.deck.apart s.stop.request.1
    have cmp := tq.2 x (s.paid_slots s.bb_two s.stop.request.1)
    have pm := s.opt.arm_pad s.deck s.an ea qm
    have win := s.stop.request.2
    rw [ta,ea,v_two _ _ qm,v_two _ _ xc] at win
    exact win.not_ge (add_le_add cmp pm)
  · exact s.noBt (by rw [tb])

include s nn in
theorem fixed_objection (aw : Walk (Edge v ρ B) a w) (wm : w ∉ M) (wn : w ≠ ρ)
    (two : R.card = 2) (rp : R ⊆ SixPool C M U) (win : value v w (B w) < value v w R)
    (tl : Top v C b l) (lp : l ∈ SixPool C M U) (mp : m ∈ SixPool C M U)
    (lm : l ≠ m) (lr : l ∉ R) (mr : m ∉ R) : False := by
  obtain ⟨o,oc,low⟩ := s.fixed_test aw wm wn two rp win
    (pair_subset (mem_sdiff.mpr ⟨lp,lr⟩) (mem_sdiff.mpr ⟨mp,mr⟩)) (card_pair lm)
  exact low.not_ge (pay_top nn tl (by simp) o oc)

include s nn no gen in
theorem arm_is_top (tm : t ∉ M) (tl : Top v C b l) : x = l := by
  obtain ⟨r,rb,rt⟩ := s.top_in_pair nn no
  have lr := top_unique gen tl rt
  rw [← lr,s.stop.packet,mem_insert,mem_singleton] at rb
  rcases rb with rfl|rfl
  · rfl
  have yb : l ∈ B b := by simp [s.stop.packet]
  have xc := s.deck.apart s.stop.request.1
  exact (s.fixed_objection nn s.stop.path tm s.tn (card_pair xc)
    (pair_subset (s.poolB s.stop.request.1) s.cp) s.stop.request.2 tl
    (s.poolB yb) s.dp (s.deck.flip.apart yb)
    (by simp [s.stop.xy.symm,s.deck.apart yb])
    (by simp [(s.deck.flip.apart s.stop.request.1).symm,s.deck.cd.symm])).elim

include s rs nn no in
theorem equal_pads (tm : t ∉ M) (xb : x ∈ A b) (ea : A a = {q,z})
    (qa : q ∈ B a) (zb : z ∈ B b) : c = e := by
  have win := s.stop.request.2
  rw [s.common_fixed rs tm] at win
  rcases (rs.six_iff c).mp s.cp with cb|ca|ce|ck
  · have eq := two_of_mem rs.ab_two xb cb (s.deck.apart s.stop.request.1)
    rw [← eq] at win
    exact (win.not_ge (source_pays rs.srcA rs.an _ s.tn)).elim
  · simp only [ea,mem_insert,mem_singleton] at ca
    exact (ca.elim (s.deck.apart qa).symm (s.deck.apart zb).symm).elim
  · exact ce
  · rw [ck] at win
    exact (win.not_ge (rs.quiet_d nn no xb s.tn)).elim

include s rs nn no in
theorem cross_paths (tm : t ∉ M) (xb : x ∈ A b) (ce : c = e) :
    Walk (Edge v ρ A) a t ∧ ¬ Walk (Edge v ρ A) b t ∧
      value v t (A t) < value v t {x,c} := by
  obtain ⟨m,xm,eb⟩ := pair_mate rs.ab_two xb
  have win := s.stop.request.2
  rw [s.common_fixed rs tm] at win
  have nbt : ¬ Walk (Edge v ρ A) b t :=
    rs.opt.no_self rs.deck rs.an s.tn eb xm (by rwa [← ce])
  exact ⟨(rs.reach nn no s.td).resolve_left nbt,nbt,win⟩

include s rs nn no in
theorem centre_pad (um : u ∉ M) (fz : f = z)
    (eb : B b = {l,z}) (ea : B a = {q,α}) (tl : Top v C b l)
    (lb : l ∈ A b) (qa : q ∈ A a) : e = α := by
  have za : z ∈ A a := fz ▸ rs.stop.request.1
  have zE := rs.deck.apart za
  have lE := rs.deck.apart lb
  have qE := rs.deck.apart qa
  have zz : z ∈ B b := by simp [eb]
  have ll : l ∈ B b := by simp [eb]
  have aa : α ∈ B a := by simp [ea]
  have win := rs.stop.request.2
  rw [fz,rs.common_fixed s um] at win
  by_contra ne
  have free : e = c ∨ e = d := by
    rcases (s.six_iff e).mp rs.cp with e₁|e₂|e₃|e₄
    · simp [ea,qE.symm,ne] at e₁
    · simp [eb,lE.symm,zE.symm] at e₂
    · exact Or.inl e₃
    · exact Or.inr e₄
  have zl := (pair_ne s.bb_two eb).symm
  have nbu : ¬ Walk (Edge v ρ B) b u := by
    have eb' := eb.trans (pair_comm l z)
    rcases free with ec|ed
    · exact s.opt.no_self s.deck s.bn rs.tn eb' zl (by rwa [← ec])
    · exact s.opt.no_self s.deck.flip s.bn rs.tn eb' zl (by rwa [← ed])
  have au := (s.reach nn no rs.td).resolve_right nbu
  have az := s.deck.no_cross s.ab aa zz
  exact s.fixed_objection nn au um rs.tn (card_pair zE)
    (pair_subset (s.poolB zz) rs.cp) win tl (s.poolB ll) (s.poolA aa)
    (s.deck.no_cross s.ab.symm ll aa)
    (by simp [zl.symm,lE]) (by simp [az,Ne.symm ne])

end Round
end
#print axioms Round.overlap
#print axioms Round.centre_hold
#print axioms Round.arm_is_top
#print axioms Round.equal_pads
#print axioms Round.cross_paths
#print axioms Round.centre_pad
end EFXNPlusFive.Homogeneous
