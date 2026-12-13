import EFXNPlusFive.OneLowBare
import EFXNPlusFive.ProtectedFloor
import EFXNPlusFive.ProtectedFloor

/-! Residual head price tests after a real third-origin request.
These comparisons attach actual replacement packets to each endpoint. -/
namespace EFXNPlusFive.Homogeneous.OneLow
open Finset Quartet ProtectedStop CommonTopRepair

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ a b j t i : I} {B : I → Finset G}
  {h c d : G} {p : I → ℕ}

/-- Two strict routes precede the possible loss at B. No pair in the
remaining physical four-set can pass the original top floor at B. -/
theorem two_path_four_cheap (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (an : a ≠ ρ) (jn : j ≠ ρ) (bn : b ≠ ρ) (jb : j ≠ b)
    (tn : t ≠ ρ) (inr : i ≠ ρ) (ord : p j < p b)
    (at' : Walk (Edge v ρ B) a t) (ji : Walk (Edge v ρ B) j i)
    (sab : Separated (Edge v ρ B) a t j i)
    (nBt : ¬ Walk (Edge v ρ B) b t) (nBi : ¬ Walk (Edge v ρ B) b i)
    {P Q R : Finset G} (pP : Packet C P) (pQ : Packet C Q)
    (winP : value v t (B t) < value v t P) (winQ : value v i (B i) < value v i Q)
    (hR : R ⊆ C) (hcR : R.card = 4)
    (stock : ∀ g, mark P g + mark Q g + mark R g =
      mark (B a) g + mark (B j) g + mark (B b) g + bit c g + bit d g) :
    ∀ S ⊆ R, S.card = 2 → ∃ g ∈ C, value v b S < v b g := by
  classical
  intro S hsub hs2
  by_contra! hgood
  have hc : (R \ S).card = 2 := by rw [card_sdiff_of_subset hsub,hcR,hs2]
  obtain ⟨e,f,ef,hdef⟩ := card_eq_two.mp hc
  have ec := hR (mem_sdiff.mp (hdef.symm ▸ (mem_insert_self e {f}))).1
  have fc := hR (mem_sdiff.mp (hdef.symm ▸ (by simp : f ∈ ({e,f} : Finset G)))).1
  have hmark (g : G) : mark S g + bit e g + bit f g = mark R g := by
    rw [add_assoc, ← mark_two ef, ← hdef]
    by_cases hg : g ∈ S
    · have hR' : g ∈ R := hsub hg
      have hm : g ∉ R \ S := fun hh => (mem_sdiff.mp hh).2 hg
      simp only [mark,hg,hR',hm,ite_true,ite_false,add_zero]
    · by_cases hR' : g ∈ R
      · have hm : g ∈ R \ S := mem_sdiff.mpr ⟨hR',hg⟩
        simp only [mark,hg,hR',hm,ite_true,ite_false,zero_add]
      · have hm : g ∉ R \ S := fun hh => hR' (mem_sdiff.mp hh).1
        simp only [mark,hg,hR',hm,ite_false,zero_add]
  obtain ⟨A,hA,et,ei,_,weak,gain⟩ := s.trial3 (o.clear s) an jn bn tn inr bn
    at' ji (show Walk (Edge v ρ B) b b from .refl) sab (Or.inl nBt) (Or.inl nBi)
    ec fc ef pP pQ (.inr ⟨hs2,hsub.trans hR⟩)
    (fun g hg => (s.paid t g hg).trans winP.le) (fun g hg => (s.paid i g hg).trans winQ.le)
    hgood (fun g => by have := hmark g; have := stock g; omega)
  refine o.earlier hA ord ?_ ?_
  · intro k kb
    by_cases kt : k = t
    · subst k; simpa [et] using winP.le
    by_cases ki : k = i
    · subst k; simpa [ei] using winQ.le
    exact weak k kt ki kb
  · by_cases jt : j = t
    · subst j; simpa [et] using winP
    by_cases ji' : j = i
    · subst j; simpa [ei] using winQ
    exact gain.2.2.1 jt ji' jb

/-- The four residual atoms in [1696] are the third pair, the unused A
arm, and the other spare. Their rejection follows from the two genuine
strict routes and high priority of the third source. -/
theorem third_four_cheap {x y : G} (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (pr : Priority v C h p)
    {u w e f : G} (aB : B a = {u,w}) (jB : B j = {e,f})
    (uw : u ≠ w) (ef : e ≠ f)
    (js : PairSource v ρ B j) (aj : a ≠ j) (bj : b ≠ j)
    (inr : i ≠ ρ) (ji : Walk (Edge v ρ B) j i)
    (highA : Top v C a h) (highJ : Top v C j h) (bTop : Top v C b x)
    (need : value v i (B i) < value v i {u,y}) :
    ∀ S ⊆ ({e,f,w,d} : Finset G), S.card = 2 →
      ∃ g ∈ C, value v b S < v b g := by
  have xy : x ≠ y := by
    intro he
    have hcard := z.last.2.2
    rw [z.packet,he,insert_eq_of_mem (mem_singleton_self _),card_singleton] at hcard
    omega
  obtain ⟨uc,wc,_,_,_,_,_,wd⟩ := s.pair_info z.first.1 aB uw
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info z.last.1 z.packet xy
  obtain ⟨ec,fc,_,_,_,_,ed,fd⟩ := s.pair_info js.1 jB ef
  have wmem : w ∈ B a := by simp [aB]
  have ew := s.no_cross aj.symm (show e ∈ B j by simp [jB]) wmem
  have fw := s.no_cross aj.symm (show f ∈ B j by simp [jB]) wmem
  have uy := s.no_cross z.separate (show u ∈ B a by simp [aB])
    (show y ∈ B b by simp [z.packet])
  have hnot : ¬ Top v C b h := fun contra => (not_lt_of_ge (contra.2 x xc)) z.badHolder
  obtain ⟨noAi,noBi⟩ := no_AB z s o nn (pr.high a b highA hnot) aB uw inr bTop need
  have noBt := o.no_self s z.last.1 z.buyer z.packet xy z.request.2
  refine two_path_four_cheap s o z.first.1 js.1 z.last.1 bj.symm z.buyer inr
    (pr.high j b highJ hnot) z.path ji (Or.inr noAi) noBt noBi
    (packet_pair xc s.pc xnc) (packet_pair uc yc uy)
    z.request.2 need (insert_subset ec (insert_subset fc (insert_subset wc
      (singleton_subset_iff.mpr s.pd)))) (by simp [ef,ew,ed,fw,fd,wd]) ?_
  intro g
  have ee : e ∉ ({f,w,d} : Finset G) := by simp [ef,ew,ed]
  rw [mark_insert ee,mark_three fw fd wd,mark_two xnc,mark_two uy,aB,jB,z.packet,
    mark_two uw,mark_two ef,mark_two xy]
  omega

/-- There is no fourth physical paired source outside the three named
ones. This uses the active deck count, not an assumption on bare sources. -/
theorem paired_origin_three (s : Deck v C h ρ B c d) (hc : C.card = 9)
    {r : I} (ha : PairSource v ρ B a) (hb : PairSource v ρ B b)
    (hj : PairSource v ρ B j) (hr : PairSource v ρ B r)
    (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j) : r = a ∨ r = b ∨ r = j := by
  classical
  by_contra! hrnot
  obtain ⟨ra,rb,rj⟩ := hrnot
  have hsub : ({a,b,j,r} : Finset I) ⊆ sources v ρ B :=
    insert_subset (mem_sources.mpr ha) (insert_subset (mem_sources.mpr hb)
      (insert_subset (mem_sources.mpr hj) (singleton_subset_iff.mpr (mem_sources.mpr hr))))
  have hcard : ({a,b,j,r} : Finset I).card = 4 := by simp [ab,aj,bj,ra.symm,rb.symm,rj.symm]
  have hle := card_le_card hsub
  have hcap := count_sources s hc
  omega

/-- A residual-arm complainant has a real third paired origin, not an
A, B or exterior bare origin. -/
theorem third_origin {x y : G} (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (ord : p a < p b) {u w : G} (aB : B a = {u,w}) (uw : u ≠ w)
    (ni : i ≠ ρ) (bTop : Top v C b x) (need : value v i (B i) < value v i {u,y})
    (other : ∀ j, PairSource v ρ B j → j ≠ b → Top v C j h) :
    ∃ j, PairSource v ρ B j ∧ j ≠ a ∧ j ≠ b ∧
      Top v C j h ∧ Walk (Edge v ρ B) j i := by
  obtain ⟨r,rn,src,path⟩ := ordinary_origin (o.clear s) ni
  obtain ⟨noA,noB⟩ := no_AB z s o nn ord aB uw ni bTop need
  have ra : r ≠ a := fun he => noA (he ▸ path)
  have rb : r ≠ b := fun he => noB (he ▸ path)
  rcases s.form r rn with ⟨q,qn,hq⟩ | ⟨hn,_⟩
  · exact (no_bare_arm z s o nn no ord aB uw ni bTop need rn src hq qn other path).elim
  · have hs : PairSource v ρ B r := ⟨rn,src,hn⟩
    exact ⟨r,hs,ra,rb,other r hs rb,path⟩

/-- The real third-source packet is quiet on d once its buyer of
u+y is reached. All source origins are handled: bare is excluded by
the high target, its own source by self-return, A and B by priced
three-path rotations on disjoint actual tickets. -/
theorem quiet_third_request {x y : G} (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (pr : Priority v C h p) (hc : C.card = 9)
    {u w e g : G} {k : I} (aB : B a = {u,w}) (jB : B j = {e,g})
    (uw : u ≠ w) (eg : e ≠ g)
    (js : PairSource v ρ B j) (aj : a ≠ j) (bj : b ≠ j)
    (inr : i ≠ ρ) (ji : Walk (Edge v ρ B) j i)
    (highA : Top v C a h) (highJ : Top v C j h) (bTop : Top v C b x)
    (need : value v i (B i) < value v i {u,y})
    (kn : k ≠ ρ) :
    ¬ Request v B d e j k := by
  intro req
  have xy : x ≠ y := by
    intro he
    have hcard := z.last.2.2
    rw [z.packet,he,insert_eq_of_mem (mem_singleton_self _),card_singleton] at hcard
    omega
  obtain ⟨uc,wc,_,_,_,_,_,_⟩ := s.pair_info z.first.1 aB uw
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info z.last.1 z.packet xy
  obtain ⟨ec,gc,_,_,_,_,ed,_⟩ := s.pair_info js.1 jB eg
  have uy := s.no_cross z.separate (show u ∈ B a by simp [aB])
    (show y ∈ B b by simp [z.packet])
  have wg := s.no_cross aj (show w ∈ B a by simp [aB]) (show g ∈ B j by simp [jB])
  have hnot : ¬ Top v C b h := fun contra => (not_lt_of_ge (contra.2 x xc)) z.badHolder
  obtain ⟨noAi,noBi⟩ := no_AB z s o nn (pr.high a b highA hnot) aB uw inr bTop need
  have noBt := o.no_self s z.last.1 z.buyer z.packet xy z.request.2
  obtain ⟨r,rn,rs,rk⟩ := ordinary_origin (o.clear s) kn
  rcases s.form r rn with ⟨q,_,rq⟩ | ⟨hpair,_⟩
  · have hh := (o.bare_mixed s.flip nn no rn rs rq js.1 jB eg kn rk req.2).2
    exact (not_lt_of_ge (highJ.2 e ec)) hh
  have hro : PairSource v ρ B r := ⟨rn,rs,hpair⟩
  have wP : ∀ f ∈ C, v k f ≤ value v k {e,d} :=
    fun f hf => (s.paid k f hf).trans req.2.le
  have wQ : ∀ f ∈ C, v i f ≤ value v i {u,y} :=
    fun f hf => (s.paid i f hf).trans need.le
  have hbal (f : G) : mark {x,c} f + mark {u,y} f + mark {e,d} f + bit w f + bit g f =
      mark (B a) f + mark (B j) f + mark (B b) f + bit c f + bit d f := by
    rw [aB,jB,z.packet,mark_two uw,mark_two eg,mark_two xy,
      mark_two xnc,mark_two uy,mark_two ed]
    omega
  rcases paired_origin_three s hc z.first z.last js hro z.separate aj bj with he|he|he
  · subst r
    have noAb : ¬Walk (Edge v ρ B) a b := fun h => z.separate (source_only z.last.2.1 h)
    obtain ⟨A,hA,ak,ai,_,weak,gain⟩ := s.trial3 (o.clear s) z.first.1 js.1 z.last.1
      kn inr z.last.1 rk ji (show Walk (Edge v ρ B) b b from .refl)
      (Or.inr noAi) (Or.inr noAb) (Or.inl noBi)
      wc gc wg (packet_pair ec s.pd ed) (packet_pair uc yc uy) (packet_pair xc s.pc xnc)
      wP wQ (fun f hf => (bTop.2 f hf).trans (in_packet nn _ (mem_insert_self _ _)))
      (fun f => by have := hbal f; omega)
    refine o.earlier hA (pr.high j b highJ hnot) ?_ ?_
    · intro r rb
      by_cases rK : r = k
      · subst r; simpa [ak] using req.2.le
      by_cases rI : r = i
      · subst r; simpa [ai] using need.le
      exact weak r rK rI rb
    · by_cases jK : j = k
      · subst j; simpa [ak] using req.2
      by_cases jI : j = i
      · subst j; simpa [ai] using need
      exact gain.2.2.1 jK jI bj.symm
  · subst r
    obtain ⟨A,hA,at',ai,ak,weak,_⟩ := s.trial3 (o.clear s) z.first.1 js.1 z.last.1
      z.buyer inr kn z.path ji rk
      (Or.inr noAi) (Or.inl noBt) (Or.inl noBi)
      wc gc wg (packet_pair xc s.pc xnc) (packet_pair uc yc uy) (packet_pair ec s.pd ed)
      (fun f hf => (s.paid t f hf).trans z.request.2.le) wQ wP hbal
    refine o.pareto hA ?_ ⟨k,by simpa [ak] using req.2⟩
    intro r
    by_cases rt : r = t
    · subst r; simpa [at'] using z.request.2.le
    by_cases ri : r = i
    · subst r; simpa [ai] using need.le
    by_cases rk' : r = k
    · subst r; simpa [ak] using req.2.le
    exact weak r rt ri rk'
  · subst r
    exact (o.no_self s.flip js.1 kn jB eg req.2) rk

/-- A quiet pair's full triple must exceed h at the reserve in some
actual head: otherwise simply append the pad and leave the true
reserved h in a paid pair. -/
theorem reserve_pays_quiet (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    {e g : G} (jn : j ≠ ρ) (jB : B j = {e,g}) (eg : e ≠ g)
    (quiet : ∀ i, i ≠ ρ → Heads v i {e,g,d} (value v i (B i))) :
    v ρ h ≤ value v ρ {e,g,d} := by
  obtain ⟨_,_,_,_,_,_,ed,gd⟩ := s.pair_info jn jB eg
  by_contra! hbad
  apply no
  have cover : v ρ h ≤ value v ρ {h,c} := in_packet nn ρ (by simp)
  have grow : value v j (B j) ≤ value v j {e,g,d} := by
    rw [jB]
    exact mono_value nn _ (by intro q hq; simp at hq ⊢; tauto)
  refine s.fill1 nn (o.clear s) jn jn
    (show Walk (Edge v ρ B) j j from .refl) cover grow ?_
    (s.safe_pair cover s.peak.1 s.pc s.ch.symm) ?_
  · intro q
    rw [mark_two s.ch.symm,mark_three eg ed gd,jB,mark_two eg]
    omega
  · intro i e he
    by_cases hi : i = ρ
    · subst i
      apply le_trans (mono_value nn ρ (erase_subset e _))
      simpa [cost] using hbad.le.trans cover
    · simpa [cost,hi] using quiet i hi e he

/-- A residual mixed request necessarily admits a complete EFX return.
Only B is repriced as low as its actual top; every deletion head
charged to B is controlled by a rejected pair in the residual four. -/
theorem residual_arm_return {x y : G} (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (pr : Priority v C h p) (hc : C.card = 9)
    {u w : G} (aB : B a = {u,w}) (uw : u ≠ w)
    (ni : i ≠ ρ) (bTop : Top v C b x) (need : value v i (B i) < value v i {u,y})
    (other : ∀ j, PairSource v ρ B j → j ≠ b → Top v C j h) :
    ∃ alloc : OwnerMap I G, IsEFX v alloc := by
  have hA := other a z.first z.separate
  have nbHigh : ¬ Top v C b h := by
    intro ht
    exact (not_lt_of_ge (ht.2 x bTop.1)) z.badHolder
  have ord := pr.high a b hA nbHigh
  obtain ⟨j,js,ja,jb,hJ,ji⟩ := third_origin z s o nn no ord aB uw ni bTop need other
  obtain ⟨e,g,eg,jB⟩ := card_eq_two.mp js.2.2
  have xy : x ≠ y := by
    intro he
    have hk := z.last.2.2
    rw [z.packet,he,insert_eq_of_mem (mem_singleton_self _),card_singleton] at hk
    omega
  obtain ⟨uc,wc,_,wh,_,_,_,_⟩ := s.pair_info z.first.1 aB uw
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info z.last.1 z.packet xy
  obtain ⟨ec,gc,_,_,_,_,ed,gd⟩ := s.pair_info js.1 jB eg
  have uy := s.no_cross z.separate (show u ∈ B a by simp [aB])
    (show y ∈ B b by simp [z.packet])
  obtain ⟨noAi,noBi⟩ := no_AB z s o nn ord aB uw ni bTop need
  have cheap := third_four_cheap z s o nn pr aB jB uw eg js ja.symm jb.symm ni ji hA hJ bTop need
  have qhead (r : I) (rn : r ≠ ρ) : Heads v r {e,g,d} (value v r (B r)) := by
    have leE : value v r {e,d} ≤ value v r (B r) := le_of_not_gt (fun hh =>
      quiet_third_request z s o nn no pr hc aB jB uw eg js ja.symm jb.symm ni ji
        hA hJ bTop need rn ⟨by simp [jB],hh⟩)
    have leG : value v r {g,d} ≤ value v r (B r) := le_of_not_gt (fun hh =>
      quiet_third_request z s o nn no pr hc aB (by rw [jB,pair_comm]) uw eg.symm
        js ja.symm jb.symm ni ji hA hJ bTop need rn ⟨by simp [jB],hh⟩)
    have leP : value v r {e,g} ≤ value v r (B r) := by
      simpa only [jB] using source_pays js.2.1 js.1 r rn
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · simpa [eg,ed] using leG
    · simpa [erase_insert_of_ne eg,gd] using leE
    · simpa [erase_insert_of_ne ed,erase_insert_of_ne gd] using leP
  let R : Finset G := {e,g,d}
  let F (r : I) := if r = ρ then value v ρ R else if r = b then v b x else value v r (B r)
  have hρ := reserve_pays_quiet s o nn no js.1 jB eg qhead
  have floors (r : I) (q : G) (hq : q ∈ C) : v r q ≤ F r := by
    by_cases rρ : r = ρ
    · subst r
      simpa [F,R] using (s.peak.2 _ hq).trans hρ
    by_cases rb : r = b
    · subst r
      simpa [F,z.last.1] using bTop.2 _ hq
    · simpa [F,rρ,rb] using s.paid r q hq
  have keep (r : I) (rn : r ≠ ρ) : F r ≤ value v r (B r) := by
    by_cases rb : r = b
    · subst r
      simpa [F,z.last.1] using s.paid b x xc
    · simp [F,rn,rb]
  have hρ' : F ρ ≤ value v ρ R := by simp [F]
  have winJ : F i ≤ value v i {u,y} := (keep i ni).trans need.le
  have winA : F a ≤ value v a {h,w} := by
    apply (keep a z.first.1).trans
    rw [aB,v_two _ _ uw,v_two _ _ wh.symm]
    exact add_le_add (hA.2 u uc) le_rfl
  have winB : F b ≤ value v b {x,c} := by
    simpa [F,z.last.1] using (in_packet nn b (show x ∈ ({x,c} : Finset G) by simp))
  have safeR : Safe v F R := by
    intro r q hq
    by_cases rρ : r = ρ
    · subst r; simp [F,mono_value nn _ (erase_subset q R)]
    by_cases rb : r = b
    · subst r
      have htwo : (R.erase q).card = 2 := by
        have hR3 : R.card = 3 := by simp [R,eg,ed,gd]
        have he := card_erase_add_one hq
        omega
      have hsub : R.erase q ⊆ ({e,g,w,d} : Finset G) := by
        intro z hz
        have hz' := mem_of_mem_erase hz
        simp [R] at hz' ⊢
        tauto
      obtain ⟨m,hm,hbad⟩ := cheap _ hsub htwo
      simpa [F,z.last.1] using hbad.le.trans (bTop.2 m hm)
    · simpa [F,rρ,rb,R] using qhead r rρ q hq
  have noAb : ¬ Walk (Edge v ρ B) b a := fun path =>
    z.separate (source_only z.first.2.1 path).symm
  obtain ⟨noAi,noBi⟩ := no_AB z s o nn ord aB uw ni bTop need
  refine s.fill3_floor nn (o.clear s) js.1 z.first.1 z.last.1 ni z.first.1 z.last.1
    ji (show Walk (Edge v ρ B) a a from .refl) (show Walk (Edge v ρ B) b b from .refl)
    (Or.inl noAi) (Or.inl noBi) (Or.inl noAb)
    F floors keep hρ' winJ winA winB ?_ safeR
    (safe_two uy (fun r => floors r u uc) (fun r => floors r y yc))
    (safe_two wh.symm (fun r => floors r h s.peak.1) (fun r => floors r w wc))
    (safe_two xnc (fun r => floors r x xc) (fun r => floors r c s.pc))
  intro q
  rw [show R = {e,g,d} from rfl,mark_three eg ed gd,mark_two uy,
    mark_two wh.symm,mark_two xnc,jB,aB,z.packet,mark_two eg,mark_two uw,mark_two xy]
  omega

#print axioms residual_arm_return
#print axioms quiet_third_request
#print axioms third_origin
#print axioms third_four_cheap
#print axioms two_path_four_cheap
end EFXNPlusFive.Homogeneous.OneLow
