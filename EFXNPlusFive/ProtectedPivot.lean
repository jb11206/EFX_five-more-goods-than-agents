import EFXNPlusFive.OneLowComplete
import EFXNPlusFive.ProtectedGeometry

/-!
# Residual pivot at a protected stop

This is the high-*buyer* form of the one-low argument. A itself may be
low and can come after B in the priority. A strict high buyer gains
before B, and the final replacement h+y is paid at that buyer, not at A.
The only third paired source, if one exists, is proved to be high.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous.Pivot
open Finset Quartet ProtectedStop CommonTopRepair
open OneLow (two_path_four_cheap paired_origin_three reserve_pays_quiet quiet_exact
  direct_high_exact high_three_returns)
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ a b t i j : I} {B : I → Finset G}
  {P D : Finset I} {h c d x y : G} {p : I → ℕ}

theorem high_third (z : Stop v ρ B h c d x y a b t) (ep : Protected v C D h ρ P B)
    (k : I) (hk : PairSource v ρ B k) (ka : k ≠ a) (kb : k ≠ b) : Top v C k h := by
  obtain ⟨r,th⟩ := z.third ep
  have km := ep.paired hk.2.2
  have kr : k = r := by simpa [th.all,hk.1,ka,kb] using km
  subst k
  rcases z.third_split ep th with h|h
  · exact ep.cut.common _ h.1
  · exact (h.1 hk.2.1).elim

theorem last_good (z : Stop v ρ B h c d x y a b t)
    (ep : Protected v C D h ρ P B) (s : Deck v C h ρ B c d)
    (o : Optimal v C h ρ B p) : Good v ρ B h d b := by
  rcases z.next with need|⟨k,g,u,hk,un,path,req⟩
  · exact Or.inl need
  obtain ⟨f,gf,ek⟩ := named_pair hk req.1
  have kb : k ≠ b := fun he => (o.no_self s.flip hk.1 un ek gf req.2) (he.symm ▸ path)
  have ka : k ≠ a := fun he => z.noPaired b u g z.last path (he ▸ req)
  have hg := (s.pair_info hk.1 ek gf).1
  exact Or.inr ⟨k,g,u,hk,un,path,req,Or.inr ((high_third z ep _ hk ka kb).2 _ hg)⟩

theorem no_A (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (pr : Priority v C h p)
    {u w : G} (aB : B a = {u,w}) (uw : u ≠ w) (inr : i ≠ ρ)
    (bTop : Top v C b x) (hi : Top v C i h) (need : value v i (B i) < value v i {u,y}) :
    ¬Walk (Edge v ρ B) a i := by
  intro path
  obtain ⟨uc,wc,_,_,_,_,_,wd⟩ := s.pair_info z.first.1 aB uw
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info z.last.1 z.packet z.xy
  have hu : u ∈ B a := by simp [aB]
  have hy : y ∈ B b := by simp [z.packet]
  have uy := s.no_cross z.separate hu hy
  have bnot := z.no_cross_b s o hu inr need
  have ord := pr.high i b hi (fun top => z.badHolder.not_ge (top.2 x xc))
  have bh : ∀ g ∈ C, v b g ≤ value v b {x,c} :=
    fun g hg => (bTop.2 g hg).trans (in_packet nn b (by simp))
  obtain ⟨A,hA,ai,_,weak,_⟩ := s.trial2 (o.clear s) z.first.1 z.last.1
    inr z.last.1 path .refl bnot wc s.pd wd
    (packet_pair uc yc uy) (packet_pair xc s.pc xnc)
    (fun g hg => (s.paid i g hg).trans need.le) bh
    (fun g => by
      rw [aB,z.packet,mark_two uw,mark_two z.xy,mark_two xnc,mark_two uy]
      omega)
  refine o.earlier hA ord ?_ (by rwa [ai])
  intro r rb
  by_cases ri : r = i
  · rw [ri,ai]; exact need.le
  · exact weak r ri rb

theorem no_bare_arm (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (ep : Protected v C D h ρ P B) {u w q : G} {r : I}
    (aB : B a = {u,w}) (uw : u ≠ w) (ni : i ≠ ρ)
    (need : value v i (B i) < value v i {u,y})
    (rn : r ≠ ρ) (src : Source v ρ B r) (rB : B r = {q}) (qC : q ∉ C)
    :
    ¬ Walk (Edge v ρ B) r i := by
  intro path
  have xy : x ≠ y := by
    intro he
    have hcard := z.last.2.2
    rw [z.packet,he,insert_eq_of_mem (mem_singleton_self _),card_singleton] at hcard
    omega
  obtain ⟨uc,wc,_,_,_,_,_,_⟩ := s.pair_info z.first.1 aB uw
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info z.last.1 z.packet xy
  have uy := s.no_cross z.separate (show u ∈ B a by simp [aB])
    (show y ∈ B b by simp [z.packet])
  have qw : q ≠ w := fun he => qC (he.symm ▸ wc)
  have good := last_good z ep s o
  have noBt := o.no_self s z.last.1 z.buyer z.packet xy z.request.2
  have noBi := z.no_cross_b s o (by simp [aB]) ni need
  have noRt : ¬ Walk (Edge v ρ B) r t := fun rt =>
    good_blocks_bare s o nn no rn src rB qC z.last z.buyer rt z.request good
  have clear := o.clear s
  obtain ⟨hρ,hR⟩ := s.bare_budget nn clear no rn src rB wc qw
  have direct {j : I} (jn : j ≠ ρ) (bj : Walk (Edge v ρ B) b j)
      (needJ : value v j (B j) < value v j {h,d}) : False := by
    have noRj : ¬ Walk (Edge v ρ B) r j := fun rp =>
      (not_lt_of_ge (s.bare_h nn clear no rn src rB jn rp)) needJ
    apply no
    refine s.fill3 nn clear z.first.1 z.last.1 rn z.buyer jn ni z.path bj path
      (Or.inl noBt) (Or.inl noRt) (Or.inl noRj)
      hρ z.request.2.le needJ.le need.le ?_ hR
      (s.safe_pair hρ xc s.pc xnc) (s.safe_pair hρ s.peak.1 s.pd s.flip.ch.symm)
      (s.safe_pair hρ uc yc uy)
    intro g
    rw [aB,z.packet,rB,mark_one,mark_two uw,mark_two xy,mark_two qw,
      mark_two xnc,mark_two s.flip.ch.symm,mark_two uy]
    omega
  rcases good with ⟨j,jn,bj,hj⟩ | ⟨j,g,k,hj,kn,bk,reqJ,hgood⟩
  · exact direct jn bj hj
  have jp : j ≠ a := by
    intro he
    exact z.noPaired b k g z.last bk (he ▸ reqJ)
  obtain ⟨f,gf,jB⟩ := named_pair hj reqJ.1
  obtain ⟨gc,fc,_,fh,_,_,gd,_⟩ := s.pair_info hj.1 jB gf
  have jb : j ≠ b := fun he =>
    (o.no_self s.flip hj.1 kn jB gf reqJ.2) (he.symm ▸ bk)
  have jr : j ≠ r := fun he => by
    have hc := hj.2.2
    rw [he,rB,card_singleton] at hc
    omega
  rcases hgood with buyer | holder
  · apply direct kn bk
    have hreq := reqJ.2
    rw [v_two _ _ gd] at hreq
    rw [v_two _ _ s.flip.ch.symm]
    exact hreq.trans_le (add_le_add buyer le_rfl)
  have noRk : ¬ Walk (Edge v ρ B) r k := by
    intro rk
    have low := (o.bare_mixed s.flip nn no rn src rB hj.1 jB gf kn rk reqJ.2).2
    exact (not_lt_of_ge holder) low
  have gainJ : value v j (B j) ≤ value v j {h,f} := by
    rw [jB,v_two _ _ gf,v_two _ _ fh.symm]
    exact add_le_add holder le_rfl
  have ar : a ≠ r := fun he => by
    have hc := z.first.2.2
    rw [he,rB,card_singleton] at hc
    omega
  have br : b ≠ r := fun he => by
    have hc := z.last.2.2
    rw [he,rB,card_singleton] at hc
    omega
  apply no
  refine s.fill3_stationary nn clear z.first.1 z.last.1 rn hj.1
    z.separate ar br jp.symm jb.symm jr.symm z.buyer kn ni hj.2.1
    z.path bk path (Or.inl noBt) (Or.inl noRt) (Or.inl noRk)
    hρ z.request.2.le reqJ.2.le need.le gainJ ?_ hR
    (s.safe_pair hρ xc s.pc xnc) (s.safe_pair hρ gc s.pd gd)
    (s.safe_pair hρ uc yc uy) (s.safe_pair hρ s.peak.1 fc fh.symm)
  intro g'
  rw [aB,z.packet,rB,jB,mark_one,mark_two uw,mark_two xy,mark_two gf,mark_two qw,
    mark_two xnc,mark_two gd,mark_two uy,mark_two fh.symm]
  omega

theorem third_four_cheap {x y : G} (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (pr : Priority v C h p)
    {u w e f : G} (aB : B a = {u,w}) (jB : B j = {e,f})
    (uw : u ≠ w) (ef : e ≠ f)
    (js : PairSource v ρ B j) (aj : a ≠ j) (bj : b ≠ j)
    (inr : i ≠ ρ) (ji : Walk (Edge v ρ B) j i)
    (highI : Top v C i h) (highJ : Top v C j h) (bTop : Top v C b x)
    (need : value v i (B i) < value v i {u,y}) :
    ∀ S ⊆ ({e,f,w,d} : Finset G), S.card = 2 →
      ∃ g ∈ C, value v b S < v b g := by
  have xy := z.xy
  obtain ⟨uc,wc,_,_,_,_,_,wd⟩ := s.pair_info z.first.1 aB uw
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info z.last.1 z.packet xy
  obtain ⟨ec,fc,_,_,_,_,ed,fd⟩ := s.pair_info js.1 jB ef
  have wmem : w ∈ B a := by simp [aB]
  have ew := s.no_cross aj.symm (show e ∈ B j by simp [jB]) wmem
  have fw := s.no_cross aj.symm (show f ∈ B j by simp [jB]) wmem
  have uy := s.no_cross z.separate (show u ∈ B a by simp [aB])
    (show y ∈ B b by simp [z.packet])
  have hnot : ¬ Top v C b h := fun contra => (not_lt_of_ge (contra.2 x xc)) z.badHolder
  have noAi := no_A z s o nn pr aB uw inr bTop highI need
  have noBi := z.no_cross_b s o (by simp [aB]) inr need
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

theorem quiet_third_request {x y : G} (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (pr : Priority v C h p) (hc : C.card = 9)
    {u w e g : G} {k : I} (aB : B a = {u,w}) (jB : B j = {e,g})
    (uw : u ≠ w) (eg : e ≠ g)
    (js : PairSource v ρ B j) (aj : a ≠ j) (bj : b ≠ j)
    (inr : i ≠ ρ) (ji : Walk (Edge v ρ B) j i)
    (highI : Top v C i h) (highJ : Top v C j h) (bTop : Top v C b x)
    (need : value v i (B i) < value v i {u,y})
    (kn : k ≠ ρ) :
    ¬ Request v B d e j k := by
  intro req
  have xy := z.xy
  obtain ⟨uc,wc,_,_,_,_,_,_⟩ := s.pair_info z.first.1 aB uw
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info z.last.1 z.packet xy
  obtain ⟨ec,gc,_,_,_,_,ed,_⟩ := s.pair_info js.1 jB eg
  have uy := s.no_cross z.separate (show u ∈ B a by simp [aB])
    (show y ∈ B b by simp [z.packet])
  have wg := s.no_cross aj (show w ∈ B a by simp [aB]) (show g ∈ B j by simp [jB])
  have hnot : ¬ Top v C b h := fun contra => (not_lt_of_ge (contra.2 x xc)) z.badHolder
  have noAi := no_A z s o nn pr aB uw inr bTop highI need
  have noBi := z.no_cross_b s o (by simp [aB]) inr need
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

theorem residual_arm_return {x y : G} (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (pr : Priority v C h p) (hc : C.card = 9)
    {u w : G} (aB : B a = {u,w}) (uw : u ≠ w)
    (ni : i ≠ ρ) (bTop : Top v C b x) (need : value v i (B i) < value v i {u,y})
    (ep : Protected v C D h ρ P B) (hI : Top v C i h) :
    ∃ alloc : OwnerMap I G, IsEFX v alloc := by
  have noAi := no_A z s o nn pr aB uw ni bTop hI need
  have noBi := z.no_cross_b s o (by simp [aB]) ni need
  obtain ⟨j,jn,src,ji⟩ := ordinary_origin (o.clear s) ni
  have ja : j ≠ a := fun he => noAi (he ▸ ji)
  have jb : j ≠ b := fun he => noBi (he ▸ ji)
  have js : PairSource v ρ B j := by
    rcases s.form j jn with ⟨q,qn,hq⟩|⟨two,_⟩
    · exact (no_bare_arm z s o nn no ep aB uw ni need jn src hq qn ji).elim
    · exact ⟨jn,src,two⟩
  have hJ := high_third z ep _ js ja jb
  obtain ⟨e,g,eg,jB⟩ := card_eq_two.mp js.2.2
  have xy := z.xy
  obtain ⟨uc,wc,_,_,_,_,_,_⟩ := s.pair_info z.first.1 aB uw
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info z.last.1 z.packet xy
  obtain ⟨ec,gc,_,_,_,_,ed,gd⟩ := s.pair_info js.1 jB eg
  have uy := s.no_cross z.separate (show u ∈ B a by simp [aB])
    (show y ∈ B b by simp [z.packet])
  have cheap := third_four_cheap z s o nn pr aB jB uw eg js ja.symm jb.symm ni ji hI hJ bTop need
  have qhead (r : I) (rn : r ≠ ρ) : Heads v r {e,g,d} (value v r (B r)) := by
    have leE : value v r {e,d} ≤ value v r (B r) := le_of_not_gt (fun hh =>
      quiet_third_request z s o nn no pr hc aB jB uw eg js ja.symm jb.symm ni ji
        hI hJ bTop need rn ⟨by simp [jB],hh⟩)
    have leG : value v r {g,d} ≤ value v r (B r) := le_of_not_gt (fun hh =>
      quiet_third_request z s o nn no pr hc aB (by rw [jB,pair_comm]) uw eg.symm
        js ja.symm jb.symm ni ji hI hJ bTop need rn ⟨by simp [jB],hh⟩)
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
  have yh : y ≠ h := fun he => s.away z.last.1 (by simp [z.packet,he])
  have winJ : F i ≤ value v i {h,y} := by
    apply ((keep i ni).trans need.le).trans
    rw [v_two _ _ uy,v_two _ _ yh.symm]
    exact add_le_add (hI.2 u uc) le_rfl
  have winA : F a ≤ value v a {u,w} := by rw [← aB]; exact keep a z.first.1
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
  refine s.fill3_floor nn (o.clear s) js.1 z.first.1 z.last.1 ni z.first.1 z.last.1
    ji (show Walk (Edge v ρ B) a a from .refl) (show Walk (Edge v ρ B) b b from .refl)
    (Or.inl noAi) (Or.inl noBi) (Or.inl noAb)
    F floors keep hρ' winJ winA winB ?_ safeR
    (safe_two yh.symm (fun r => floors r h s.peak.1) (fun r => floors r y yc))
    (safe_two uw (fun r => floors r u uc) (fun r => floors r w wc))
    (safe_two xnc (fun r => floors r x xc) (fun r => floors r c s.pc))
  intro q
  rw [show R = {e,g,d} from rfl,mark_three eg ed gd,mark_two yh.symm,
    mark_two uw,mark_two xnc,jB,aB,z.packet,mark_two eg,mark_two uw,mark_two xy]
  omega

/-- A high-only cross market is impossible even if the supplying
holder A is low. Hence there is an actual low buyer, with no condition
on that buyer's priority or source. -/
theorem witness (z : Stop v ρ B h c d x y a b t)
    (ep : Protected v C D h ρ P B) (s : Deck v C h ρ B c d)
    (o : Optimal v C h ρ B p) (pr : Priority v C h p)
    (hc : C.card = 9) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (bTop : Top v C b x) : PivotWitness v C h ρ B y a := by
  by_contra absent
  have high (g : G) (ga : g ∈ B a) (i : I) (ni : i ≠ ρ)
      (need : value v i (B i) < value v i {g,y}) : Top v C i h := by
    by_contra low
    exact absent ⟨g,ga,i,ni,low,need⟩
  have xy := z.xy
  have noBt := z.noB s o
  obtain ⟨u,w,uw,aB⟩ := card_eq_two.mp z.first.2.2
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info z.last.1 z.packet xy
  have hy : y ∈ B b := by simp [z.packet]
  have uy := s.no_cross z.separate (show u ∈ B a by simp [aB]) hy
  have wy := s.no_cross z.separate (show w ∈ B a by simp [aB]) hy
  have headsL (i : I) (ni : i ≠ ρ) : Heads v i {u,w,y} (value v i (B i)) := by
    have hP : value v i {u,w} ≤ value v i (B i) := by
      simpa [aB] using source_pays z.first.2.1 z.first.1 i ni
    have hU : value v i {u,y} ≤ value v i (B i) := le_of_not_gt (fun hn =>
      no (residual_arm_return z s o nn no pr hc aB uw ni bTop hn ep (high u (by simp [aB]) i ni hn)))
    have hW : value v i {w,y} ≤ value v i (B i) := le_of_not_gt (fun hn =>
      no (residual_arm_return z s o nn no pr hc (by rw [aB,pair_comm]) uw.symm ni bTop hn ep (high w (by simp [aB]) i ni hn)))
    intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simpa [uw,uy] using hW
    · simpa [erase_insert_of_ne uw,wy] using hU
    · simpa [erase_insert_of_ne uy,erase_insert_of_ne wy] using hP
  apply no
  by_cases quiet : Heads v ρ {u,w,y} (v ρ h)
  · exact quiet_exact s nn (o.clear s) z.first.1 z.last.1 z.separate z.buyer z.path
      noBt aB z.packet uw xy xc bTop z.request.2.le quiet headsL
  · unfold Heads at quiet
    push Not at quiet
    have high : ∃ e ∈ ({u,w,y} : Finset G), v ρ h ≤ value v ρ (({u,w,y} : Finset G).erase e) :=
      let ⟨e,he,hv⟩ := quiet
      ⟨e,he,hv.le⟩
    have direct {r : I} (rn : r ≠ ρ) (br : Walk (Edge v ρ B) b r)
        (gain : value v r (B r) ≤ value v r {h,d}) : ∃ alloc : OwnerMap I G, IsEFX v alloc :=
      direct_high_exact s nn (o.clear s) z.first.1 z.last.1 z.separate z.buyer rn
        z.path br noBt aB z.packet uw xy xc z.request.2.le gain high headsL
    rcases last_good z ep s o with ⟨r,rn,br,hr⟩ | ⟨m,g,r,ms,rn,br,req,hgood⟩
    · exact direct rn br hr.le
    obtain ⟨l',gl,mB⟩ := named_pair ms req.1
    obtain ⟨gc,lc,_,lh,_,_,gd,_⟩ := s.pair_info ms.1 mB gl
    rcases hgood with buyer | holder
    · apply direct rn br
      have hm := req.2
      rw [v_two v r gd] at hm
      rw [v_two v r s.flip.ch.symm]
      exact hm.le.trans (add_le_add buyer le_rfl)
    have ma : m ≠ a := fun he => z.noPaired b r g z.last br (he ▸ req)
    have mb : m ≠ b := fun he =>
      (o.no_self s.flip ms.1 rn mB gl req.2) (he.symm ▸ br)
    have gainM : value v m (B m) ≤ value v m {h,l'} := by
      rw [mB,v_two v m gl,v_two v m lh.symm]
      exact add_le_add holder le_rfl
    refine high_three_returns s nn (o.clear s) z.first.1 z.last.1 ms.1 z.buyer rn ms.1
      z.path br (show Walk (Edge v ρ B) m m from .refl)
      (Or.inl noBt)
      (Or.inr (fun pa => ma (source_only ms.2.1 pa).symm))
      (Or.inr (fun pb => mb (source_only ms.2.1 pb).symm))
      high z.request.2.le req.2.le gainM ?_ headsL
      ?_ ?_ ?_
    · intro q
      rw [aB,z.packet,mB,mark_three uw uy wy,mark_two xnc,mark_two gd,mark_two lh.symm,
        mark_two uw,mark_two xy,mark_two gl]
      omega
    · exact ⟨(card_pair xnc).le,insert_subset xc (singleton_subset_iff.mpr s.pc)⟩
    · exact ⟨(card_pair gd).le,insert_subset gc (singleton_subset_iff.mpr s.pd)⟩
    · exact ⟨(card_pair lh.symm).le,insert_subset s.peak.1 (singleton_subset_iff.mpr lc)⟩


end
#print axioms high_third
#print axioms last_good
#print axioms residual_arm_return
#print axioms witness
end EFXNPlusFive.Homogeneous.Pivot

