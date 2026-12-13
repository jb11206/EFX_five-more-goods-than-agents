import EFXNPlusFive.ProtectedGood
import EFXNPlusFive.OneLowExit

/-! Guard extraction from the actual named stop when there is only one
low paired holder. Neither a fabricated path nor an extra head invoice
is assumed in these statements. -/
namespace EFXNPlusFive.Homogeneous.OneLow
open Finset Quartet ProtectedStop CommonTopRepair

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ a b t : I} {B : I → Finset G}
  {h c d x y : G} {p : I → ℕ}

/-- With a high A, no mixed d request exists on A: its real supplying
source would be either one of the excluded paired predecessors, or a
bare source whose active return forces A's arm strictly above h. -/
theorem quiet_request (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (highA : Top v C a h) {u : G} {i : I} (hi : i ≠ ρ) :
    ¬ Request v B d u a i := by
  intro rq
  obtain ⟨r,rn,src,path⟩ := ordinary_origin (o.clear s) hi
  rcases s.form r rn with ⟨q,_,eq⟩ | ⟨hcard,_⟩
  · obtain ⟨w,uw,eqA⟩ := named_pair z.first rq.1
    have ua := (s.pair_info z.first.1 eqA uw).1
    have hh := o.bare_mixed s.flip nn no rn src eq z.first.1 eqA uw hi path rq.2
    exact not_lt_of_ge (highA.2 u ua) hh.2
  · exact z.noPaired r i u ⟨rn,src,hcard⟩ path rq

theorem quiet_packet (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (highA : Top v C a h) {u w : G} (aB : B a = {u,w}) (uw : u ≠ w) :
    ∀ i, i ≠ ρ → Heads v i {u,w,d} (value v i (B i)) := by
  obtain ⟨_,_,_,_,_,_,ud,wd⟩ := s.pair_info z.first.1 aB uw
  intro i hi e he
  have hp : value v i {u,w} ≤ value v i (B i) := by
    simpa only [aB] using source_pays z.first.2.1 z.first.1 i hi
  have hq : value v i {u,d} ≤ value v i (B i) :=
    le_of_not_gt (fun ht => quiet_request z s o nn no highA hi
      ⟨by simp [aB],ht⟩)
  have hr : value v i {w,d} ≤ value v i (B i) :=
    le_of_not_gt (fun ht => quiet_request z s o nn no highA hi
      ⟨by simp [aB],ht⟩)
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · simpa [uw,ud] using hr
  · simpa [erase_insert_of_ne uw,wd] using hq
  · simpa [erase_insert_of_ne ud,erase_insert_of_ne wd] using hp

/-- Under nonexistence, the paid quiet packet's only remaining offending
head is at the reserve, above the actual h+c pair. -/
theorem quiet_reserve_head (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (highA : Top v C a h) {u w : G} (aB : B a = {u,w}) (uw : u ≠ w) :
    ∃ e ∈ ({u,w,d} : Finset G),
      value v ρ {h,c} < value v ρ (({u,w,d} : Finset G).erase e) := by
  obtain ⟨_,_,_,_,_,_,ud,wd⟩ := s.pair_info z.first.1 aB uw
  by_contra! none
  apply no
  have hρ : v ρ h ≤ value v ρ {h,c} := in_packet nn ρ (by simp)
  have grow : value v a (B a) ≤ value v a {u,w,d} := by
    rw [aB]
    exact mono_value nn _ (by intro q hq; simp at hq ⊢; tauto)
  refine s.fill1 nn (o.clear s) z.first.1 z.first.1
    (show Walk (Edge v ρ B) a a from .refl) hρ grow ?_
    (s.safe_pair hρ s.peak.1 s.pc s.ch.symm) ?_
  · intro g
    rw [mark_two s.ch.symm,mark_three uw ud wd,aB,mark_two uw]
    omega
  · intro i e he
    by_cases hi : i = ρ
    · subst i; simpa [cost] using none e he
    · simpa [cost,hi] using quiet_packet z s o nn no highA aB uw i hi e he

/-- When no other paired source is low, the actual B continuation is good:
its mixed destination cannot be B by its own return, and any distinct
paired destination is high at its real arm. -/
theorem good_last (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (highOther : ∀ j, PairSource v ρ B j → j ≠ b → Top v C j h) :
    Good v ρ B h d b := by
  rcases z.next with h | ⟨j,u,k,hj,hk,path,req⟩
  · exact Or.inl h
  · obtain ⟨w,uw,ej⟩ := named_pair hj req.1
    have jb : j ≠ b := fun he => (o.no_self s.flip hj.1 hk ej uw req.2) (he.symm ▸ path)
    have uc := (s.pair_info hj.1 ej uw).1
    exact Or.inr ⟨j,u,k,hj,hk,path,req,Or.inr ((highOther j hj jb).2 u uc)⟩

/-- The low holder's chosen maximum really is x. A dearer third-slot
arm would either be transferred on the actual D suffix or, if that
suffix does not exist, be paid by replacing its holder's arm with h. -/
theorem low_maximum (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (generic : Function.Injective (value v b))
    (hc : C.card = 9)
    {j : I} {u w k l f : G}
    (jn : j ≠ ρ) (aj : a ≠ j) (bj : b ≠ j)
    (highA : Top v C a h) (highD : Top v C j h)
    (aB : B a = {u,w}) (jB : B j = {k,l}) (uw : u ≠ w) (kl : k ≠ l)
    (paid4 : ∀ Q ⊆ ({u,w,y,d} : Finset G), Q.card = 2 →
      ∃ g ∈ C, value v b Q < v b g)
    (top : Top v C b f) : f = x := by
  classical
  have xy : x ≠ y := by
    intro he
    have hcard := z.last.2.2
    rw [z.packet,he,insert_eq_of_mem (mem_singleton_self _),card_singleton] at hcard
    omega
  obtain ⟨xc,_,_,_,xnc,_,_,_⟩ := s.pair_info z.last.1 z.packet xy
  have jsub : B j ⊆ C := by
    rcases s.form j jn with ⟨r,_,hr⟩ | hpair
    · have he := congrArg Finset.card jB
      rw [hr,card_singleton,card_pair kl] at he
      contradiction
    · exact hpair.2
  have tests := low_top_from_cheap s o nn hc z.first.1 z.last.1 jn z.separate aj bj
    aB z.packet uw xy jsub z.badHolder generic paid4 top
  rcases tests with hf | hf
  · exact hf
  rw [jB,mem_insert,mem_singleton] at hf
  obtain ⟨m, fm, jfm⟩ : ∃ m, f ≠ m ∧ B j = {f,m} := by
    rcases hf with rfl | rfl
    · exact ⟨l,kl,jB⟩
    · exact ⟨k,kl.symm,by rw [jB,pair_comm]⟩
  have hm : m ∈ B j := by rw [jfm]; simp
  have hff : f ∈ B j := by rw [jfm]; simp
  have hx : x ∈ B b := by rw [z.packet]; simp
  have hy : y ∈ B b := by rw [z.packet]; simp
  have fx : f ≠ x := s.no_cross bj.symm hff hx
  have fy : f ≠ y := s.no_cross bj.symm hff hy
  obtain ⟨fc,mc,_,mh,_,_,_,md⟩ := s.pair_info jn jfm fm
  have fgt : v b x < v b f := lt_of_le_of_ne (top.2 x xc) (by
    intro he
    have hs : value v b {x} = value v b {f} := by simpa only [v_one] using he
    exact fx (singleton_inj.mp (generic hs)).symm)
  have winB : value v b (B b) < value v b {f,y} := by
    rw [z.packet,v_two v b xy,v_two v b fy]
    exact add_lt_add_of_lt_of_le fgt le_rfl
  have tB : t ≠ b := by
    intro he
    exact (o.no_self s z.last.1 z.buyer z.packet xy z.request.2) (by subst t; exact .refl)
  have noBt := o.no_self s z.last.1 z.buyer z.packet xy z.request.2
  have clear := o.clear s
  by_cases jpath : Walk (Edge v ρ B) j t
  · obtain ⟨A,deck,et,eb,keep,_,gain,_⟩ := s.trial2 clear jn z.last.1 z.buyer z.last.1
      jpath (show Walk (Edge v ρ B) b b from .refl) noBt mc s.pd md
      (packet_pair xc s.pc xnc) (packet_pair fc (s.pair_info z.last.1 z.packet xy).2.1 fy)
      (fun g hg => (s.paid t g hg).trans z.request.2.le)
      (fun g hg => (s.paid b g hg).trans winB.le)
      (fun g => by
        rw [jfm,z.packet,mark_two fm,mark_two xy,mark_two xnc,mark_two fy]
        omega)
    exfalso
    refine o.pareto deck ?_ ⟨b,by simpa [eb] using winB⟩
    intro i
    by_cases it : i = t
    · subst i; simpa [et] using z.request.2.le
    · by_cases ib : i = b
      · subst i; simpa [eb] using winB.le
      · exact keep i it ib
  · have dnrb : ¬ Walk (Edge v ρ B) j b := fun wlk =>
      bj (source_only z.last.2.1 wlk).symm
    obtain ⟨e,he,hbig⟩ := quiet_reserve_head z s o nn no highA aB uw
    have hρ : v ρ h ≤ value v ρ ({u,w,d} : Finset G) :=
      (in_packet nn ρ (by simp : h ∈ ({h,c} : Finset G))).trans
        (hbig.le.trans (mono_value nn ρ (erase_subset e _)))
    have winD : value v j (B j) ≤ value v j {h,m} := by
      rw [jfm,v_two v j fm,v_two v j mh.symm]
      exact add_le_add (highD.2 f fc) le_rfl
    exfalso
    apply no
    refine s.fill3 nn clear z.first.1 z.last.1 jn z.buyer z.last.1 jn
      z.path (show Walk (Edge v ρ B) b b from .refl) (show Walk (Edge v ρ B) j j from .refl)
      (Or.inl noBt) (Or.inl jpath) (Or.inl dnrb)
      hρ z.request.2.le winB.le winD ?_ ?_
      (s.safe_pair hρ xc s.pc xnc)
      (s.safe_pair hρ fc (s.pair_info z.last.1 z.packet xy).2.1 fy)
      (s.safe_pair hρ s.peak.1 mc mh.symm)
    · obtain ⟨_,_,_,_,_,_,ud,wd⟩ := s.pair_info z.first.1 aB uw
      intro g
      rw [aB,z.packet,jfm,mark_two uw,mark_two xy,mark_two fm,
        mark_three uw ud wd,mark_two xnc,mark_two fy,mark_two mh.symm]
      omega
    · intro i e he
      by_cases hi : i = ρ
      · subst i; simpa [cost] using mono_value nn ρ (erase_subset e ({u,w,d} : Finset G))
      · simpa [cost,hi] using quiet_packet z s o nn no highA aB uw i hi e he

/-- If an arm of A with y is demanded, neither A nor B can supply
that demand. B is excluded by two strict returns. A is excluded by a
priority comparison in which B is the only possible loser and already
pays its genuine top x at the replacement packet. -/
theorem no_AB (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (ord : p a < p b)
    {u w : G} {i : I} (aB : B a = {u,w}) (uw : u ≠ w) (inr : i ≠ ρ)
    (bTop : Top v C b x) (need : value v i (B i) < value v i {u,y}) :
    (¬ Walk (Edge v ρ B) a i) ∧ (¬ Walk (Edge v ρ B) b i) := by
  have xy : x ≠ y := by
    intro he
    have hcard := z.last.2.2
    rw [z.packet,he,insert_eq_of_mem (mem_singleton_self _),card_singleton] at hcard
    omega
  obtain ⟨uc,wc,_,_,_,_,_,wd⟩ := s.pair_info z.first.1 aB uw
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info z.last.1 z.packet xy
  have hu : u ∈ B a := by simp [aB]
  have hy : y ∈ B b := by simp [z.packet]
  have uy := s.no_cross z.separate hu hy
  have sep := o.no_self s z.last.1 z.buyer z.packet xy z.request.2
  have bnot : ¬ Walk (Edge v ρ B) b i := by
    intro path
    obtain ⟨A,hA,at',ai,weak,_,_,_⟩ := s.trial2 (o.clear s) z.first.1 z.last.1
      z.buyer inr z.path path sep wc s.pd wd (packet_pair xc s.pc xnc)
      (packet_pair uc yc uy)
      (fun g hg => (s.paid t g hg).trans z.request.2.le)
      (fun g hg => (s.paid i g hg).trans need.le)
      (fun g => by
        rw [aB,z.packet,mark_two uw,mark_two xy,mark_two xnc,mark_two uy]
        omega)
    refine o.pareto hA ?_ ⟨i,by simpa [ai] using need⟩
    intro j
    by_cases jt : j = t
    · subst j; simpa [at'] using z.request.2.le
    · by_cases ji : j = i
      · subst j; simpa [ai] using need.le
      · exact weak j jt ji
  refine ⟨?_,bnot⟩
  intro path
  have bh : ∀ g ∈ C, v b g ≤ value v b {x,c} :=
    fun g hg => (bTop.2 g hg).trans (in_packet nn b (by simp))
  obtain ⟨A,hA,ai,_,weak,_,gain,_⟩ := s.trial2 (o.clear s) z.first.1 z.last.1
    inr z.last.1 path (show Walk (Edge v ρ B) b b from .refl) bnot wc s.pd wd
    (packet_pair uc yc uy) (packet_pair xc s.pc xnc)
    (fun g hg => (s.paid i g hg).trans need.le) bh
    (fun g => by
      rw [aB,z.packet,mark_two uw,mark_two xy,mark_two xnc,mark_two uy]
      omega)
  refine o.earlier hA ord ?_ ?_
  · intro j jb
    by_cases ji : j = i
    · subst j; simpa [ai] using need.le
    · exact weak j ji jb
  · by_cases e : a = i
    · subst a; simpa [ai] using need
    · exact gain e z.separate

#print axioms no_AB
#print axioms low_maximum
#print axioms quiet_request
#print axioms quiet_reserve_head
#print axioms good_last
end EFXNPlusFive.Homogeneous.OneLow
