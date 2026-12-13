import EFXNPlusFive.BroadPrices
import EFXNPlusFive.SingleBoard

/-! Actual paid articles in the market on two broad targets. Only
the selector, not any downstream market assignment, is used to infer
the original whole-path restrictions. -/
namespace EFXNPlusFive.Homogeneous.Broad
open Finset Quartet Exchange Single
open ProtectedStop (mem_sources cycle_sources PairSource Sole CycleFrame Cycle PhysicalOffer Offered BroadFrame
  source_only three_charged_rows high_cone named_pair walk_away)

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}
  {D L : Finset I} {F H : I → ℝ} {U V A : I → Finset G} {S Z : Finset G}
  {σ : Equiv.Perm I} {α β : ℝ}

namespace Twin
variable (s : Twin v C h ρ B c d p i k j)
include s

theorem k_rows (kr : Walk (Edge v ρ B) k r) : r ∈ rows ρ i :=
  mem_rows.mpr ⟨walk_away kr s.knr,
    fun e => s.ik.symm (source_only s.srcI.2.1 (e ▸ kr))⟩

theorem j_rows (jr : Walk (Edge v ρ B) j r) : r ∈ rows ρ i :=
  mem_rows.mpr ⟨walk_away jr s.jnr,
    fun e => s.ij.symm (source_only s.srcI.2.1 (e ▸ jr))⟩

theorem pair_play (a : Via v ρ B k P) (b : Via v ρ B j Q)
    (no : ¬Via v ρ B j P ∨ ¬Via v ρ B k Q) :
    Tables v ρ i B k j P Q := by
  obtain ⟨t,dem,kt⟩ := a
  obtain ⟨w,dem',jw⟩ := b
  have sep : Separated (Edge v ρ B) k t j w :=
    no.imp (fun h jt => h ⟨t,dem,jt⟩) (fun h kw => h ⟨w,dem',kw⟩)
  exact two_routes s.clear kt jw sep (fun _ kr _ => s.k_rows kr) (fun _ jr _ => s.j_rows jr)
    (by rw [pair_at_k s.kj]; exact dem.2.le)
    (by rw [pair_at_j]; exact dem'.2.le)
    (fun _ _ rk rj => pair_other rk rj)

theorem one_play (a : Via v ρ B k P)
    (weak : ∀ r ∈ rows ρ i, r ≠ j → F r ≤ old v B r)
    (paid : F j ≤ value v j Q) :
    Sold v (rows ρ i) F (pairBook B k j P Q) := by
  obtain ⟨t,dem,kt⟩ := a
  obtain ⟨σ,path⟩ := route s.clear kt
  have fix : Within (rows ρ i) σ := by
    intro a ad
    by_contra ne
    exact ad (s.k_rows (path.along _ ne).1)
  have hj : σ j = j := by
    by_contra ne
    exact s.kj (source_only s.srcJ.2.1 (path.along _ ne).1)
  refine ⟨σ,fix,?_⟩
  intro r rd
  by_cases rj : r = j
  · rw [rj,hj,pair_at_j]; exact paid
  apply le_trans (weak _ rd rj)
  by_cases rt : r = t
  · rw [rt,path.endslot,pair_at_k s.kj]; exact dem.2.le
  have rk' : σ r ≠ k := fun e => rt (σ.injective (e.trans path.endslot.symm))
  have rj' : σ r ≠ j := fun e => rj (σ.injective (e.trans hj.symm))
  rw [pair_other rk' rj']
  exact keep_old (path.loose _ rt)

theorem add_release (sb : Sold v (rows ρ i) F (pairBook B k j P Q))
    (rk : r ≠ k) (rj : r ≠ j) (sub : B r ⊆ T) :
    Sold v (rows ρ i) F (extra B k j r P Q T) := by
  apply Sold.upgrade sb
  intro a
  rw [pair_other rk rj]
  exact v_mono v s.nn _ sub

theorem novel_free (ct : c ∈ T) : Novel B ρ i T :=
  fun r _ he => s.deck.free r (he.symm ▸ ct)

theorem novel_cross (ia : a ≠ n) (la : l ∈ B a) (mn : m ∈ B n)
    (lt : l ∈ T) (mt : m ∈ T) : Novel B ρ i T := by
  intro r _ eq
  have lr : l ∈ B r := eq.symm ▸ lt
  have mr : m ∈ B r := eq.symm ▸ mt
  exact ia ((s.deck.distinct la lr).trans (s.deck.distinct mr mn))

theorem buyer_at (shown : Shown (rows ρ i) A U) (pay : Pays v (rows ρ i) (old v B) U)
    (rd : r ∈ rows ρ i) (nov : Novel B ρ i (A r)) : Bid v ρ B (A r) := by
  obtain ⟨σ,fix,eq⟩ := shown
  have td := fix.symm.mem rd
  have le := pay _ td
  rw [eq,σ.apply_symm_apply] at le
  exact ⟨_,(mem_rows.mp td).1,lt_of_le_of_ne le (fun e => nov _ td (s.gen _ e))⟩

theorem two_info (sale : Tables v ρ i B k j P Q)
    (nov : Novel B ρ i P) (nov' : Novel B ρ i Q) :
    Bid v ρ B P ∧ Bid v ρ B Q ∧
    (Via v ρ B k P ∨ Via v ρ B k Q) ∧ (Via v ρ B j P ∨ Via v ρ B j Q) := by
  obtain ⟨σ,fix,pay⟩ := sale
  have chain : Chains (Edge v ρ B) (rows ρ i) {k,j} σ := by
    refine chains_of_sale s.deck s.gen (by simp) ?_ fix pay
    intro a _ na
    simp only [mem_insert,mem_singleton,not_or] at na
    exact pair_other na.1 na.2
  have each (r : I) (rd : r ∈ rows ρ i) (novel : Novel B ρ i (pairBook B k j P Q r)) :
      Demand v ρ B (pairBook B k j P Q r) (σ.symm r) := by
    have td := fix.symm.mem rd
    have le := pay _ td
    rw [σ.apply_symm_apply] at le
    exact ⟨(mem_rows.mp td).1,lt_of_le_of_ne le (fun eq => novel _ td (s.gen _ eq))⟩
  have pk := each k s.kd (by rwa [pair_at_k s.kj])
  have qj := each j s.jd (by rwa [pair_at_j])
  rw [pair_at_k s.kj] at pk
  rw [pair_at_j] at qj
  have start {r : I} (rd : r ∈ rows ρ i) (mem : r ∈ ({k,j} : Finset I)) :
      Via v ρ B r P ∨ Via v ρ B r Q := by
    obtain ⟨a,am,_,path⟩ := chain.initial rd mem s.clear
    simp only [mem_insert,mem_singleton] at am
    rcases am with rfl|rfl
    · exact Or.inl ⟨_,pk,path⟩
    · exact Or.inr ⟨_,qj,path⟩
  exact ⟨⟨_,pk⟩,⟨_,qj⟩,start s.kd (by simp),start s.jd (by simp)⟩

theorem impossible_k (nov : Novel B ρ i P) (nov' : Novel B ρ i Q)
    (kp : Only v ρ B k P) (kq : Only v ρ B k Q) :
    ¬Tables v ρ i B k j P Q := by
  intro sale
  exact (s.two_info sale nov nov').2.2.2.elim
    (kp.ban s.srcJ s.kj.symm) (kq.ban s.srcJ s.kj.symm)

theorem impossible_j (nov : Novel B ρ i P) (nov' : Novel B ρ i Q)
    (jp : Only v ρ B j P) (jq : Only v ρ B j Q) :
    ¬Tables v ρ i B k j P Q := by
  intro sale
  exact (s.two_info sale nov nov').2.2.1.elim
    (jp.ban s.srcK s.kj) (jq.ban s.srcK s.kj)

theorem pair_covered (lC : l ∈ C) (mC : m ∈ C) (lm : l ≠ m) :
    Covered v ρ B h i {l,m} := by
  have old : Safe v (old v B) {l,m} :=
    safe_two lm (fun a => s.deck.paid a l lC) (fun a => s.deck.paid a m mC)
  have price : Safe v (fun a => if a = i ∨ a = ρ then v a h else value v a (B a)) {l,m} := by
    have le (q : G) (qc : q ∈ C) (a : I) :
        v a q ≤ if a = i ∨ a = ρ then v a h else value v a (B a) := by
      split
      · rename_i ht
        rcases ht with rfl|rfl
        · exact s.highI.2 _ qc
        · exact s.deck.peak.2 _ qc
      exact s.deck.paid _ _ qc
    exact safe_two lm (le _ lC) (le _ mC)
  exact ⟨fun a _ => old a,by simpa using price ρ,by simpa using price i⟩

theorem before (r : I) (rn : r ≠ ρ) (src : Source v ρ B r)
    (rk : r ≠ k) (rj : r ≠ j) :
    r = i ∨ ∃ m ∉ C, B r = {m} := by
  rcases s.deck.form r rn with bare|⟨two,_⟩
  · exact Or.inr bare
  have hr := mem_sources.mpr (show PairSource v ρ B r from ⟨rn,src,two⟩)
  rw [cycle_sources s.deck s.hc s.tri s.ik s.ij s.kj,mem_insert,mem_insert,mem_singleton] at hr
  exact Or.inl (hr.resolve_right (fun h => h.elim rk rj))

/-- A nonmarket source cannot support any affordable three-article
decomposition alongside k and j. For a bare source the unchanged
stationary i explicitly accepts h and the unused label. -/
theorem external (rn : r ≠ ρ) (src : Source v ρ B r)
    (rk : r ≠ k) (rj : r ≠ j) (rt : Walk (Edge v ρ B) r t)
    (kw : Walk (Edge v ρ B) k w) (ja : Walk (Edge v ρ B) j a)
    (sk : Separated (Edge v ρ B) r t k w) (sj : Separated (Edge v ρ B) r t j a)
    (skj : Separated (Edge v ρ B) k w j a)
    (wt : value v t (B t) ≤ value v t T) (wp : value v w (B w) ≤ value v w P)
    (wq : value v a (B a) ≤ value v a Q)
    (lC : l ∈ C) (lh : l ≠ h)
    (bal : ∀ g, mark T g + mark P g + mark Q g + bit l g =
      mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g)
    (ct : Covered v ρ B h i T) (cp : Covered v ρ B h i P) (cq : Covered v ρ B h i Q) :
    False := by
  have tn := walk_away rt rn
  have wn := walk_away kw s.knr
  have an := walk_away ja s.jnr
  apply s.no
  by_cases ri : r = i
  · subst r
    have hr := in_packet s.nn ρ (show h ∈ ({h,l} : Finset G) by simp)
    have guard {Y : Finset G} (cy : Covered v ρ B h i Y) : Safe v (cost v ρ B {h,l}) Y :=
      fun m g gy => lift_cost ((cy.2.1 g gy).trans hr) (fun n nn => cy.1 n nn g gy) m
    refine s.deck.fill3 s.nn s.clear s.inr s.knr s.jnr tn wn an rt kw ja sk sj skj
      hr wt wp wq ?_ (s.deck.safe_pair hr s.deck.peak.1 lC lh.symm) (guard ct)
      (guard cp) (guard cq)
    intro g
    rw [mark_two lh.symm]
    have := bal g
    omega
  obtain ⟨m,mC,rm⟩ := (s.before _ rn src rk rj).resolve_left ri
  let F := fun a => if a = i ∨ a = ρ then v a h else value v a (B a)
  have floor (a : I) (g : G) (gc : g ∈ C) : v a g ≤ F a := by
    unfold F
    split
    · rename_i h'
      rcases h' with rfl|rfl
      · exact s.highI.2 g gc
      · exact s.deck.peak.2 g gc
    exact s.deck.paid _ _ gc
  have old (a : I) : F a ≤ value v a (B a) := by
    unfold F
    split
    · exact s.deck.paid _ _ s.deck.peak.1
    exact le_rfl
  have covered {Y : Finset G} (cy : Covered v ρ B h i Y) : Safe v F Y := by
    intro n g gy
    by_cases ni : n = i
    · subst n; simpa [F] using cy.2.2 g gy
    by_cases nr : n = ρ
    · subst n; simpa [F] using cy.2.1 g gy
    simpa [F,ni,nr] using cy.1 n nr g gy
  have hr : F ρ ≤ value v ρ {m} := by
    have e := s.deck.expensive s.nn s.clear s.no rn src rm
    simpa [F,v_one] using (in_packet s.nn ρ (show h ∈ ({h,d} : Finset G) by simp)).trans e.le
  have hi : F i ≤ value v i {h,l} := by
    simpa [F] using in_packet s.nn i (show h ∈ ({h,l} : Finset G) by simp)
  refine s.deck.fill3_stationary_floor s.nn s.clear rn s.knr s.jnr s.inr rk rj s.kj
    ri s.ik.symm s.ij.symm tn wn an s.srcI.2.1 rt kw ja sk sj skj F floor (fun n _ _ => old n)
    hr ((old t).trans wt) ((old w).trans wp) ((old a).trans wq) hi ?_
    (safe_packet_floor s.nn s.deck.peak.1 floor (Or.inl ⟨m,mC,rfl⟩))
    (covered ct) (covered cp) (covered cq)
    (safe_packet_floor s.nn s.deck.peak.1 floor (pair_pkt s.deck.peak.1 lC lh.symm))
  intro g
  rw [rm,mark_two lh.symm]
  have := bal g
  omega


end Twin

namespace Sheet
variable (s : Sheet v C h ρ B c d p i k j u b x y f z)
include s

theorem novelT : Novel B ρ i {x,y,b} := s.novel_cross s.ik s.bi s.xk (by simp) (by simp)
theorem novelU : Novel B ρ i {x,y,z} := s.novel_cross s.kj s.xk s.zj (by simp) (by simp)
theorem novelS : Novel B ρ i {x,b,z} := s.novel_cross s.ik s.bi s.xk (by simp) (by simp)
theorem novelJ : Novel B ρ i {u,z} := s.novel_cross s.ij s.ui s.zj (by simp) (by simp)
theorem novelL : Novel B ρ i {f,b} := s.novel_cross s.ij s.bi s.fj (by simp) (by simp)
theorem novelN : Novel B ρ i {f,y} := s.novel_cross s.kj s.yk s.fj (by simp) (by simp)
theorem novelP : Novel B ρ i {u,d} := s.flip.novel_free (by simp)
theorem novelK : Novel B ρ i {f,c} := s.novel_free (by simp)

theorem via_J (sale : Tables v ρ i B k j {x,y,b} {f,c}) : Via v ρ B j {x,y,b} :=
  (s.two_info sale s.novelT s.novelK).2.2.2.resolve_right (s.onlyK.ban s.srcJ s.kj.symm)

theorem via_N (sale : Tables v ρ i B k j {x,b,z} {u,d}) : Via v ρ B k {x,b,z} :=
  (s.two_info sale s.novelS s.novelP).2.2.1.resolve_right (s.onlyP.ban s.srcK s.kj)

theorem via_S (sale : Tables v ρ i B k j {x,b,z} {f,c}) : Via v ρ B j {x,b,z} :=
  (s.two_info sale s.novelS s.novelK).2.2.2.resolve_right (s.onlyK.ban s.srcJ s.kj.symm)


theorem purchase (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Tables v ρ i B k j {f,c} {u,d} :=
  s.pair_play (fk.via s.clear s.onlyK) (up.via s.clear s.onlyP)
    (Or.inl (s.onlyK.ban s.srcJ s.kj.symm))

theorem onlyJ_if (via : Via v ρ B j {x,y,b}) (fk : Bid v ρ B {f,c}) :
    Only v ρ B k {u,z} := by
  intro r rn src buyer
  by_contra rk
  have rj : r ≠ j := fun e => s.noJ (e ▸ buyer)
  obtain ⟨t,dem,rt⟩ := buyer
  obtain ⟨a,req,ja⟩ := via
  obtain ⟨w,fw⟩ := s.oV fk
  refine s.external rn src rk rj rt fw.path ja
    (Or.inr fun rw => rk (fw.only r rn src rw))
    (Or.inr fun ra => (s.billT.sources r rn src ⟨_,req,ra⟩).elim rk rj)
    (Or.inl (fw.avoids s.srcJ s.kj.symm))
    dem.2.le fw.req.2.le req.2.le s.deck.pd s.deck.flip.ch ?_
    (s.pair_covered s.uC s.zC s.uz) (s.pair_covered s.fC s.deck.pc s.fc)
    s.billT.covered
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.uz,mark_two s.fc,mark_three s.xy s.bx.symm s.by'.symm,
    mark_two s.ub,mark_two s.xy,mark_two s.fz]
  omega

theorem onlyJ (via : Via v ρ B j {x,y,b}) : Only v ρ B k {u,z} := by
  obtain ⟨t,tn,req|req⟩ := s.ov
  · exact s.onlyJ_if via ⟨t,tn,req.2⟩
  · exact s.flip.onlyJ_if via ⟨t,tn,req.2⟩

theorem onlyB_if (ax : PhysicalOffer v C h ρ B c i k x a) :
    Only v ρ B i {u,y} := by
  obtain ⟨l,w,aw⟩ := s.rotate.flip.offer
  obtain ⟨m,lm,ej⟩ := named_pair s.srcJ aw.req.1
  rintro r rn rs ⟨t,⟨tn,win⟩,rt⟩
  exact ProtectedStop.forward_only s.deck s.opt s.pr s.nn s.no s.hc s.tri s.ik s.ij s.kj
    s.Xi s.Xk ej s.ub s.xy lm ax.tn aw.tn ax.path aw.path ax.req aw.req tn rn rs rt win

theorem onlyB : Only v ρ B i {u,y} := by
  obtain ⟨t,tn,req|req⟩ := s.ox
  · exact s.onlyB_if (s.witness tn req)
  · exact s.flip.onlyB_if (s.toCycleFrame.flip.witness tn req)

theorem noB (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c})
    (via : Via v ρ B j {x,b,z}) : ¬Bid v ρ B {u,y} := by
  intro bid
  obtain ⟨a,dem,ja⟩ := via
  obtain ⟨t,req,it⟩ := bid.via s.clear s.onlyB
  obtain ⟨w,fw⟩ := s.oV fk
  refine s.external s.inr s.srcI.2.1 s.ik s.ij it fw.path ja
    (Or.inr (fw.avoids s.srcI s.ik))
    (Or.inl (s.onlyB.miss s.srcJ s.ij.symm req))
    (Or.inl (fw.avoids s.srcJ s.kj.symm)) req.2.le fw.req.2.le dem.2.le
    s.deck.pd s.deck.flip.ch ?_ (s.pair_covered s.uC s.yC s.uy)
    (s.pair_covered s.fC s.deck.pc s.fc) (s.billS up fk).covered
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.uy,mark_two s.fc,mark_three s.bx.symm s.xz s.bz,
    mark_two s.ub,mark_two s.xy,mark_two s.fz]
  omega

end Sheet
end EFXNPlusFive.Homogeneous.Broad
