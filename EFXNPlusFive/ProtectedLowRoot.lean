import EFXNPlusFive.ProtectedHighBuyers

/-! A low paired root in a live triangle must offer its own top
active label. The earlier gain belongs to a genuine high mixed
buyer; it need not belong to a high source row. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {ρ a b j : I} {B : I → Finset G}
variable {h c d : G} {p : I → ℕ}

set_option maxHeartbeats 1500000 in
theorem low_root_bank (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j)
    (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    (low : ¬ Top v C a h)
    {u : G} {t' : I} (tn : t' ≠ ρ) (jt : Walk (Edge v ρ B) j t')
    (req : Request v B d u a t') :
    Top v C a u ∧
      ∃ z, u ≠ z ∧ B a = {u,z} ∧
      ∀ (r : I), (r = b ∨ r = j) →
        ∀ e ∈ insert z (B r), value v a ((insert z (B r)).erase e) < v a u := by
  classical
  have ha := (tri false).1.1
  have hb := (tri false).2.1.1
  have hj := (tri false).2.2.1
  obtain ⟨u',uu',ea⟩ := named_pair ha req.1
  obtain ⟨_,_,v',w,wn,bw,rew⟩ : Mixed v ρ B c b j := (tri false).2.1
  obtain ⟨j',vv',ej⟩ := named_pair hj rew.1
  obtain ⟨x,y,xy,eb⟩ := card_eq_two.mp hb.2.2
  obtain ⟨uc,u'c,_,_,_,_,ud,_⟩ := s.pair_info ha.1 ea uu'
  obtain ⟨vc,jc,_,_,v'c,j'c,_,_⟩ := s.pair_info hj.1 ej vv'
  obtain ⟨xc,yc,_,_,_,_,_,_⟩ := s.pair_info hb.1 eb xy
  have ht := high_buyers s o pr nn no hc tri ab aj bj true hj ha tn jt req
  have ord := pr.high t' a ht low
  have noJa : ¬ Walk (Edge v ρ B) j a :=
    fun w => aj (source_only ha.2.1 w).symm
  have noBa : ¬ Walk (Edge v ρ B) b a :=
    fun w => ab (source_only ha.2.1 w).symm
  let E (k : Bool) := Mixed v ρ B (if k then d else c)
  have noBt : ¬ Walk (Edge v ρ B) b t' := by
    intro bt
    have e : E true b a := ⟨hb,ha,u,t',tn,bt,req⟩
    have rot (k : Bool) : E k j a ∧ E k b j ∧ E k a b :=
      ⟨(tri k).2.2,(tri k).2.1,(tri k).1⟩
    exact bj (only_origin (two_colour s o hc) rot true e)
  have u'in : u' ∈ B a := by simp [ea]
  have v'u' := s.no_cross aj.symm (show v' ∈ B j by simp [ej]) u'in
  have j'u' := s.no_cross aj.symm (show j' ∈ B j by simp [ej]) u'in
  have u'free : u' ≠ c := s.apart u'in
  have xu' := s.no_cross ab.symm (show x ∈ B b by simp [eb]) u'in
  have yu' := s.no_cross ab.symm (show y ∈ B b by simp [eb]) u'in
  have xj' := s.no_cross bj (show x ∈ B b by simp [eb]) (show j' ∈ B j by simp [ej])
  have yj' := s.no_cross bj (show y ∈ B b by simp [eb]) (show j' ∈ B j by simp [ej])
  let R : Finset G := {v',j',u',c}
  let S : Finset G := {x,y,u',j'}
  have r4 : R.card = 4 := by simp [R,vv',v'u',v'c,j'u',j'c,u'free]
  have s4 : S.card = 4 := by simp [S,xy,xu',xj',yu',yj',j'u'.symm]
  have cheapR : ∀ Q ⊆ R, Q.card = 2 → ∃ g ∈ C, value v a Q < v a g := by
    refine last_two_cheap s o ha.1 hj.1 ha.1 tn ord (show Walk (Edge v ρ B) a a from .refl)
      jt noJa (packet_pair uc s.pd ud) (insert_subset vc (insert_subset jc (insert_subset u'c
        (singleton_subset_iff.mpr s.pc)))) r4 req.2 ?_
    intro q
    have qv : v' ∉ ({j',u',c} : Finset G) := by simp [vv',v'u',v'c]
    rw [show R = {v',j',u',c} from rfl,mark_insert qv,mark_three j'u' j'c u'free,
      ea,ej,mark_two uu',mark_two vv',mark_two ud]
    omega
  have cheapS : ∀ Q ⊆ S, Q.card = 2 → ∃ g ∈ C, value v a Q < v a g := by
    refine last_three_cheap s o ha.1 hj.1 hb.1 ha.1 tn wn ord
      (show Walk (Edge v ρ B) a a from .refl) jt bw
      (Or.inl noJa) (Or.inl noBa) (Or.inl noBt)
      (packet_pair uc s.pd ud) (packet_pair vc s.pc v'c)
      (insert_subset xc (insert_subset yc (insert_subset u'c (singleton_subset_iff.mpr jc))))
      s4 req.2 rew.2 ?_
    intro q
    have qx : x ∉ ({y,u',j'} : Finset G) := by simp [xy,xu',xj']
    rw [show S = {x,y,u',j'} from rfl,mark_insert qx,mark_three yu' yj' j'u'.symm,
      ea,ej,eb,mark_two uu',mark_two vv',mark_two xy,mark_two ud,mark_two v'c]
    omega
  obtain ⟨g,hgc,hmax⟩ := exists_max_image C (v a) ⟨u,uc⟩
  have gage : Top v C a g := ⟨hgc,hmax⟩
  have less_set (Q : Finset G) (q4 : Q.card = 4)
      (hcheap : ∀ P ⊆ Q, P.card = 2 → ∃ q ∈ C, value v a P < v a q) :
      ∀ q ∈ Q, v a q < v a g := by
    intro q hq
    have h' := card_erase_add_one hq
    obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < (Q.erase q).card)
    have hr' := mem_erase.mp hr
    obtain ⟨q',hq',hbad⟩ := hcheap {q,r}
      (insert_subset hq (singleton_subset_iff.mpr hr'.2)) (card_pair hr'.1.symm)
    exact ((in_packet nn a (mem_insert_self _ _)).trans_lt hbad).trans_le (hmax q' hq')
  have gneH : g ≠ h := fun e => low (e ▸ gage)
  have gneC : g ≠ c := fun e => lt_irrefl _ (less_set R r4 cheapR c (by simp [R]) |>.trans_le (e ▸ le_rfl))
  have gneD : g ≠ d := by
    intro e
    have hdle := o.arm_pad s.flip ha.1 ea uu'
    have hlt := (hdle.trans_lt (less_set R r4 cheapR u' (by simp [R])))
    exact lt_irrefl _ (e ▸ hlt)
  obtain ⟨r,hr⟩ := s.cover gneC gneD
  have hcr : r ∈ chargedRows C B := by
    by_cases hrρ : r = ρ
    · subst r
      exact mem_chargedRows.mpr (by rw [s.fix]; exact singleton_subset_iff.mpr s.peak.1)
    · rcases s.form r hrρ with ⟨q,hq,heq⟩ | hpair
      · rw [heq,mem_singleton] at hr
        exact (hq (hr ▸ hgc)).elim
      · exact mem_chargedRows.mpr hpair.2
  rw [three_charged_rows s hc ha hb hj ab aj bj,mem_insert,mem_insert,mem_insert,mem_singleton] at hcr
  have gue : g = u := by
    rcases hcr with he | he | he | he
    · rw [he,ea,mem_insert,mem_singleton] at hr
      rcases hr with he | he
      · exact he
      · exact (lt_irrefl _ (less_set R r4 cheapR g (by simp [R,he]))).elim
    · rw [he,eb,mem_insert,mem_singleton] at hr
      exact (lt_irrefl _ (less_set S s4 cheapS g
        (by rcases hr with h|h <;> simp [S,h]))).elim
    · rw [he,ej,mem_insert,mem_singleton] at hr
      exact (lt_irrefl _ (less_set R r4 cheapR g
        (by rcases hr with h|h <;> simp [R,h]))).elim
    · rw [he,s.fix,mem_singleton] at hr
      exact (gneH hr).elim
  refine ⟨gue ▸ gage, u',uu',ea,?_⟩
  intro r hr e he
  rcases hr with heq | heq
  · subst r

    have hnc : u' ∉ B b := by
      intro hx
      rw [eb,mem_insert,mem_singleton] at hx
      exact hx.elim xu'.symm yu'.symm
    have hCard : (insert u' (B b)).card = 3 := by
      rw [card_insert_of_notMem hnc,eb,card_pair xy]
    have hhead : ((insert u' (B b)).erase e).card = 2 := by
      have hcount := card_erase_add_one he
      omega
    have hsub : (insert u' (B b)).erase e ⊆ S := by
      intro q hq
      have hq' := mem_of_mem_erase hq
      simp [eb,S] at hq' ⊢
      tauto
    obtain ⟨m,hm,hbad⟩ := cheapS _ hsub hhead
    exact hbad.trans_le (gue ▸ hmax m hm)
  · subst r
    have hnc : u' ∉ B j := by
      intro hx
      rw [ej,mem_insert,mem_singleton] at hx
      exact hx.elim v'u'.symm j'u'.symm
    have hCard : (insert u' (B j)).card = 3 := by
      rw [card_insert_of_notMem hnc,ej,card_pair vv']
    have hhead : ((insert u' (B j)).erase e).card = 2 := by
      have hcount := card_erase_add_one he
      omega
    have hsub : (insert u' (B j)).erase e ⊆ R := by
      intro q hq
      have hq' := mem_of_mem_erase hq
      simp [ej,R] at hq' ⊢
      tauto
    obtain ⟨m,hm,hbad⟩ := cheapR _ hsub hhead
    exact hbad.trans_le (gue ▸ hmax m hm)

theorem low_root_offer_top (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j)
    (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    (low : ¬ Top v C a h) {u : G} {t' : I}
    (tn : t' ≠ ρ) (jt : Walk (Edge v ρ B) j t')
    (req : Request v B d u a t') : Top v C a u :=
  (low_root_bank s o pr nn no hc tri ab aj bj low tn jt req).1

#print axioms low_root_bank
#print axioms low_root_offer_top
end EFXNPlusFive.Homogeneous.ProtectedStop
