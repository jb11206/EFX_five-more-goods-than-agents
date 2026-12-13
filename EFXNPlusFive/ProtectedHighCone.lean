import EFXNPlusFive.ProtectedHighBuyers

/-! One high paired source has a completely high cone. The proof uses
three exact families of two-good tests and the genuine earlier gain,
not a blanket high assumption on bare observers. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {ρ a b j t : I} {B : I → Finset G}
variable {h c d : G} {p : I → ℕ}

theorem last_one_cheap (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (an : a ≠ ρ) (tn : t ≠ ρ) (ord : p a < p t)
    (at' : Walk (Edge v ρ B) a t)
    {X : Finset G} (xC : X ⊆ C) (x4 : X.card = 4)
    (stock : ∀ g, mark X g = mark (B a) g + bit c g + bit d g) :
    ∀ S ⊆ X, S.card = 2 → ∃ g ∈ C, value v t S < v t g := by
  classical
  intro S hsub hs
  by_contra! hbad
  obtain ⟨e,f,he,hf,ef,hm⟩ := four_stock hsub x4 hs
  obtain ⟨A,ok,_,weak,_,gain⟩ := s.trial1 (o.clear s) an tn at'
    (xC he) (xC hf) ef (.inr ⟨hs,hsub.trans xC⟩) hbad
    (fun g => (hm g).trans (stock g))
  exact o.earlier ok ord weak (gain (fun eq => (ne_of_lt ord) (congrArg p eq)))

/-- The earlier route can come first in the simultaneous placement;
separation requires only the absence of a path to its buyer. -/
theorem last_two_swap (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    {u : I} (an : a ≠ ρ) (jn : j ≠ ρ) (tn : t ≠ ρ) (un : u ≠ ρ)
    (ord : p u < p t)
    (at' : Walk (Edge v ρ B) a t) (ju : Walk (Edge v ρ B) j u)
    (sep : ¬ Walk (Edge v ρ B) a u)
    {P X : Finset G} (pP : Packet C P) (xC : X ⊆ C) (x4 : X.card = 4)
    (win : value v u (B u) < value v u P)
    (stock : ∀ g, mark P g + mark X g = mark (B a) g + mark (B j) g + bit c g + bit d g) :
    ∀ S ⊆ X, S.card = 2 → ∃ g ∈ C, value v t S < v t g := by
  classical
  intro S hsub hS
  by_contra! hbad
  obtain ⟨e,f,he,hf,ef,hm⟩ := four_stock hsub x4 hS
  obtain ⟨A,ok,au,_,keep,_⟩ := s.trial2 (o.clear s) jn an un tn ju at' sep
    (xC he) (xC hf) ef pP (.inr ⟨hS,hsub.trans xC⟩)
    (fun g hg => (s.paid u g hg).trans win.le) hbad
    (fun g => by have := stock g; have := hm g; omega)
  refine o.earlier ok ord ?_ (by simpa [au] using win)
  intro i hi
  by_cases hu : i = u
  · subst i; simpa [au] using win.le
  · exact keep i hu hi

set_option maxHeartbeats 900000 in
theorem high_cone (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    (haH : Top v C a h) (tn : t ≠ ρ) (path : Walk (Edge v ρ B) a t) :
    Top v C t h := by
  classical
  by_contra hlow
  have ha := (tri false).1.1
  have hb := (tri false).2.1.1
  have hj := (tri false).2.2.1
  obtain ⟨_,_,u,u',un,ju,reqU⟩ : Mixed v ρ B d j a := (tri true).2.2
  obtain ⟨_,_,v',v'',vn,bv,reqV⟩ : Mixed v ρ B c b j := (tri false).2.1
  obtain ⟨z,uz,aB⟩ := named_pair ha reqU.1
  obtain ⟨w,vw,jB⟩ := named_pair hj reqV.1
  obtain ⟨x,y,xy,bB⟩ := card_eq_two.mp hb.2.2
  obtain ⟨uc,zc,_,_,uC,zC,uD,zD⟩ := s.pair_info ha.1 aB uz
  obtain ⟨vc,wc,_,_,vC,wC,_,_⟩ := s.pair_info hj.1 jB vw
  obtain ⟨xc,yc,_,_,_,_,_,_⟩ := s.pair_info hb.1 bB xy
  have vz := s.no_cross aj.symm (show v' ∈ B j by simp [jB]) (show z ∈ B a by simp [aB])
  have wz := s.no_cross aj.symm (show w ∈ B j by simp [jB]) (show z ∈ B a by simp [aB])
  have xz := s.no_cross ab.symm (show x ∈ B b by simp [bB]) (show z ∈ B a by simp [aB])
  have yz := s.no_cross ab.symm (show y ∈ B b by simp [bB]) (show z ∈ B a by simp [aB])
  have xw := s.no_cross bj (show x ∈ B b by simp [bB]) (show w ∈ B j by simp [jB])
  have yw := s.no_cross bj (show y ∈ B b by simp [bB]) (show w ∈ B j by simp [jB])
  have highU := high_buyers s o pr nn no hc tri ab aj bj true hj ha un ju reqU
  have noAu := o.no_self s.flip ha.1 un aB uz reqU.2
  let E (k : Bool) := Mixed v ρ B (if k then d else c)
  have model : TwoColour (sources v ρ B) E := two_colour s o hc
  have toJ (k : Bool) : E k b j ∧ E k a b ∧ E k j a :=
    ⟨(tri k).2.1,(tri k).1,(tri k).2.2⟩
  have toA (k : Bool) : E k j a ∧ E k b j ∧ E k a b :=
    ⟨(tri k).2.2,(tri k).2.1,(tri k).1⟩
  have noAv : ¬Walk (Edge v ρ B) a v'' := fun path =>
    ab (only_origin model toJ false (show E false a j from ⟨ha,hj,v',v'',vn,path,reqV⟩))
  have noBu : ¬Walk (Edge v ρ B) b u' := fun path =>
    bj (only_origin model toA true (show E true b a from ⟨hb,ha,u,u',un,path,reqU⟩))
  let Q : Finset G := {u,z,c,d}
  let R : Finset G := {v',w,z,c}
  let S : Finset G := {x,y,z,w}
  have q4 : Q.card = 4 := by simp [Q,uz,uC,uD,zC,zD,s.cd]
  have r4 : R.card = 4 := by simp [R,vw,vz,vC,wz,wC,zC]
  have s4 : S.card = 4 := by simp [S,xy,xz,xw,yz,yw,wz.symm]
  have cheapQ : ∀ T ⊆ Q, T.card = 2 → ∃ g ∈ C, value v t T < v t g := by
    refine last_one_cheap s o ha.1 tn (pr.high _ _ haH hlow) path
      (insert_subset uc (insert_subset zc (insert_subset s.pc (singleton_subset_iff.mpr s.pd))))
      q4 ?_
    intro g
    have ne : u ∉ ({z,c,d} : Finset G) := by simp [uz,uC,uD]
    rw [show Q = {u,z,c,d} from rfl,mark_insert ne,mark_three zC zD s.cd,aB,mark_two uz]
    omega
  have cheapR : ∀ T ⊆ R, T.card = 2 → ∃ g ∈ C, value v t T < v t g := by
    refine last_two_swap s o ha.1 hj.1 tn un (pr.high _ _ highU hlow) path ju noAu
      (packet_pair uc s.pd uD) (insert_subset vc (insert_subset wc
        (insert_subset zc (singleton_subset_iff.mpr s.pc)))) r4 reqU.2 ?_
    intro g
    have ne : v' ∉ ({w,z,c} : Finset G) := by simp [vw,vz,vC]
    rw [show R = {v',w,z,c} from rfl,mark_insert ne,mark_three wz wC zC,aB,jB,
      mark_two uz,mark_two vw,mark_two uD]
    omega
  have cheapS : ∀ T ⊆ S, T.card = 2 → ∃ g ∈ C, value v t T < v t g := by
    refine last_three_cheap s o ha.1 hj.1 hb.1 tn un vn (pr.high _ _ highU hlow)
      path ju bv (Or.inr noAu) (Or.inr noAv) (Or.inl noBu)
      (packet_pair uc s.pd uD) (packet_pair vc s.pc vC)
      (insert_subset xc (insert_subset yc (insert_subset zc (singleton_subset_iff.mpr wc))))
      s4 reqU.2 reqV.2 ?_
    intro g
    have ne : x ∉ ({y,z,w} : Finset G) := by simp [xy,xz,xw]
    rw [show S = {x,y,z,w} from rfl,mark_insert ne,mark_three yz yw wz.symm,
      aB,jB,bB,mark_two uz,mark_two vw,mark_two xy,mark_two uD,mark_two vC]
    omega
  obtain ⟨g,hgc,hg⟩ := exists_max_image C (v t) ⟨h,s.peak.1⟩
  have exclude (X : Finset G) (x4 : X.card = 4)
      (cheap : ∀ T ⊆ X, T.card = 2 → ∃ q ∈ C, value v t T < v t q) :
      g ∉ X := by
    intro hmem
    have hcard := card_erase_add_one hmem
    obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < (X.erase g).card)
    have hne := (mem_erase.mp hr).1.symm
    obtain ⟨q,hq,hm⟩ := cheap {g,r}
      (insert_subset hmem (singleton_subset_iff.mpr ((mem_erase.mp hr).2))) (card_pair hne)
    exact (not_lt_of_ge ((hg q hq).trans (in_packet nn _ (mem_insert_self _ _)))) hm
  have ngQ := exclude Q q4 cheapQ
  have ngR := exclude R r4 cheapR
  have ngS := exclude S s4 cheapS
  have gnc : g ≠ c := fun he => ngQ (by simp [Q,he])
  have gnd : g ≠ d := fun he => ngQ (by simp [Q,he])
  obtain ⟨r,hr⟩ := s.cover gnc gnd
  have hcr : r ∈ chargedRows C B := by
    by_cases hrρ : r = ρ
    · subst r; exact mem_chargedRows.mpr (by rw [s.fix]; exact singleton_subset_iff.mpr s.peak.1)
    · rcases s.form r hrρ with ⟨q,hq,heq⟩ | hpair
      · rw [heq,mem_singleton] at hr
        exact (hq (hr ▸ hgc)).elim
      · exact mem_chargedRows.mpr hpair.2
  rw [three_charged_rows s hc ha hb hj ab aj bj,mem_insert,mem_insert,mem_insert,mem_singleton] at hcr
  rcases hcr with he|he|he|he
  · rw [he,aB,mem_insert,mem_singleton] at hr
    exact ngQ (by rcases hr with rfl|rfl <;> simp [Q])
  · rw [he,bB,mem_insert,mem_singleton] at hr
    exact ngS (by rcases hr with rfl|rfl <;> simp [S])
  · rw [he,jB,mem_insert,mem_singleton] at hr
    exact ngR (by rcases hr with rfl|rfl <;> simp [R])
  · rw [he,s.fix,mem_singleton] at hr
    exact hlow ⟨s.peak.1,fun q hq => hr ▸ hg q hq⟩

#print axioms high_cone
end EFXNPlusFive.Homogeneous.ProtectedStop
