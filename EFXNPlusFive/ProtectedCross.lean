import EFXNPlusFive.ProtectedTrialBlock

/-! Cross-pair payment between consecutive triangle slots.
For a bare origin the omitted third holder retains its original pair:
its offered arm is replaced by h at the actual high mixed buyer. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {ρ a b j : I} {B : I → Finset G}
variable {h c d : G} {p : I → ℕ}

set_option maxHeartbeats 650000 in
theorem forward_mate_paid (s : Deck v C h ρ B c d)
    (o : Optimal v C h ρ B p) (pr : Priority v C h p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    {u z x y : G} (aB : B a = {u,z}) (bB : B b = {x,y})
    (uz : u ≠ z) (xy : x ≠ y)
    {tA tJ : I} (tn : tA ≠ ρ) (jn : tJ ≠ ρ)
    (pa : Walk (Edge v ρ B) a tA) (pj : Walk (Edge v ρ B) j tJ)
    (reqA : Request v B c y b tA) (reqJ : Request v B c u a tJ) :
    ∀ i, i ≠ ρ → value v i {z,x} ≤ value v i (B i) := by
  classical
  have ha := (tri false).1.1
  have hb := (tri false).2.1.1
  have hj := (tri false).2.2.1
  obtain ⟨_,_,w,tB,bn,pb,reqB⟩ : Mixed v ρ B d b j := (tri true).2.1
  obtain ⟨f,wf,jB⟩ := named_pair hj reqB.1
  obtain ⟨uc,zc,_,_,uC,_,_,_⟩ := s.pair_info ha.1 aB uz
  obtain ⟨xc,yc,_,_,_,yC,_,_⟩ := s.pair_info hb.1 bB xy
  obtain ⟨wc,fc,_,_,_,_,wD,_⟩ := s.pair_info hj.1 jB wf
  have zx := s.no_cross ab (show z ∈ B a by simp [aB]) (show x ∈ B b by simp [bB])
  have yf := s.no_cross bj (show y ∈ B b by simp [bB]) (show f ∈ B j by simp [jB])
  have uf := s.no_cross aj (show u ∈ B a by simp [aB]) (show f ∈ B j by simp [jB])
  let E (k : Bool) := Mixed v ρ B (if k then d else c)
  have he : TwoColour (sources v ρ B) E := two_colour s o hc
  have toA (k : Bool) : E k j a ∧ E k b j ∧ E k a b :=
    ⟨(tri k).2.2,(tri k).2.1,(tri k).1⟩
  have toB (k : Bool) : E k a b ∧ E k j a ∧ E k b j :=
    ⟨(tri k).1,(tri k).2.2,(tri k).2.1⟩
  -- The order required by only_origin is incoming, next incoming, last.
  have toj (k : Bool) : E k b j ∧ E k a b ∧ E k j a :=
    ⟨(tri k).2.1,(tri k).1,(tri k).2.2⟩
  have nAtB : ¬Walk (Edge v ρ B) a tB :=
    fun pth => ab (only_origin he toj true (show E true a j from ⟨ha,hj,w,tB,bn,pth,reqB⟩))
  have nAtJ : ¬Walk (Edge v ρ B) a tJ :=
    fun pth => aj (only_origin he toA false (show E false a a from ⟨ha,ha,u,tJ,jn,pth,reqJ⟩))
  have nBtJ : ¬Walk (Edge v ρ B) b tJ :=
    fun pth => bj (only_origin he toA false (show E false b a from ⟨hb,ha,u,tJ,jn,pth,reqJ⟩))
  have nBtA : ¬Walk (Edge v ρ B) b tA :=
    fun pth => ab (only_origin he toB false (show E false b b from ⟨hb,hb,y,tA,tn,pth,reqA⟩)).symm
  have nJtA : ¬Walk (Edge v ρ B) j tA :=
    fun pth => aj (only_origin he toB false (show E false j b from ⟨hj,hb,y,tA,tn,pth,reqA⟩)).symm
  have nJtB : ¬Walk (Edge v ρ B) j tB :=
    fun pth => bj (only_origin he toj true (show E true j j from ⟨hj,hj,w,tB,bn,pth,reqB⟩)).symm
  intro i inr
  by_contra! win
  obtain ⟨r,rn,rs,ri⟩ := ordinary_origin (o.clear s) inr
  rcases s.form r rn with ⟨q,qC,rB⟩ | ⟨hcard,_⟩
  · obtain ⟨_,_,bareA⟩ := actual_high_bare s o pr nn no hc tri ab aj bj hb tn reqA
    obtain ⟨highB,_,bareB⟩ :=
      actual_high_bare s.flip o pr nn no hc tri.flip ab aj bj hj bn reqB
    have qU : q ≠ u := fun e => qC (e.symm ▸ uc)
    obtain ⟨hr,hR⟩ := s.bare_budget nn (o.clear s) no rn rs rB uc qU
    have hwin : value v tB (B tB) ≤ value v tB {h,d} := by
      have w' := reqB.2
      rw [v_two v tB wD] at w'
      rw [v_two v tB s.flip.ch.symm]
      exact w'.le.trans (add_le_add (highB.2 w wc) le_rfl)
    apply no
    refine s.fill3 nn (o.clear s) rn ha.1 hb.1 inr tn bn ri pa pb
      (Or.inr (bareA r q rn rs rB qC)) (Or.inr (bareB r q rn rs rB qC))
      (Or.inr nAtB) hr win.le reqA.2.le hwin ?_ hR
      (s.safe_pair hr zc xc zx) (s.safe_pair hr yc s.pc yC)
      (s.safe_pair hr s.peak.1 s.pd s.flip.ch.symm)
    intro g
    rw [rB,aB,bB,mark_one,mark_two uz,mark_two xy,mark_two qU,
      mark_two zx,mark_two yC,mark_two s.flip.ch.symm]
    omega
  · have rsrc : PairSource v ρ B r := ⟨rn,rs,hcard⟩
    have hr := mem_sources.mpr rsrc
    rw [cycle_sources s hc tri ab aj bj,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with h | h | h
    · subst r
      refine o.ban3 s ha.1 hb.1 hj.1 inr bn jn ri pb pj
        (Or.inr nAtB) (Or.inr nAtJ) (Or.inr nBtJ)
        yc fc yf (packet_pair zc xc zx) (packet_pair wc s.pd wD)
        (packet_pair uc s.pc uC) win reqB.2 reqJ.2 ?_
      intro g
      rw [aB,bB,jB,mark_two uz,mark_two xy,mark_two wf,
        mark_two zx,mark_two wD,mark_two uC]
      omega
    · subst r
      refine o.ban2 s ha.1 hb.1 tn inr pa ri nBtA uc s.pd
        (s.flip.apart (i:=a) (by simp [aB])) (packet_pair yc s.pc yC)
        (packet_pair zc xc zx) reqA.2 win ?_
      intro g
      rw [aB,bB,mark_two uz,mark_two xy,mark_two yC,mark_two zx]
      omega
    · subst r
      refine o.ban3 s hj.1 ha.1 hb.1 inr tn bn ri pa pb
        (Or.inr nJtA) (Or.inr nJtB) (Or.inr nAtB)
        uc fc uf (packet_pair zc xc zx) (packet_pair yc s.pc yC)
        (packet_pair wc s.pd wD) win reqA.2 reqB.2 ?_
      intro g
      rw [jB,aB,bB,mark_two wf,mark_two uz,mark_two xy,
        mark_two zx,mark_two yC,mark_two wD]
      omega

set_option maxHeartbeats 650000 in
/-- The other adjacent slot has the same paid-neighbour test. The
stationary root is now the middle slot; its offered arm is replaced by
h at the high buyer rather than exposing it from the source as a head. -/
theorem backward_mate_paid (s : Deck v C h ρ B c d)
    (o : Optimal v C h ρ B p) (pr : Priority v C h p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    {u z x y : G} (aB : B a = {u,z}) (jB : B j = {x,y})
    (uz : u ≠ z) (xy : x ≠ y)
    {tB tJ : I} (bn : tB ≠ ρ) (jn : tJ ≠ ρ)
    (pb : Walk (Edge v ρ B) b tB) (pj : Walk (Edge v ρ B) j tJ)
    (reqB : Request v B c y j tB) (reqJ : Request v B c u a tJ) :
    ∀ i, i ≠ ρ → value v i {z,x} ≤ value v i (B i) := by
  classical
  have ha := (tri false).1.1
  have hb := (tri false).2.1.1
  have hj := (tri false).2.2.1
  obtain ⟨_,_,w,tA,an,pa,reqA⟩ : Mixed v ρ B d a b := (tri true).1
  obtain ⟨f,wf,bB⟩ := named_pair hb reqA.1
  obtain ⟨uc,zc,_,_,uC,_,_,_⟩ := s.pair_info ha.1 aB uz
  obtain ⟨xc,yc,_,_,_,yC,_,_⟩ := s.pair_info hj.1 jB xy
  obtain ⟨wc,fc,_,_,_,_,wD,_⟩ := s.pair_info hb.1 bB wf
  have zx := s.no_cross aj (show z ∈ B a by simp [aB]) (show x ∈ B j by simp [jB])
  have yf := s.no_cross bj.symm (show y ∈ B j by simp [jB]) (show f ∈ B b by simp [bB])
  have uf := s.no_cross ab (show u ∈ B a by simp [aB]) (show f ∈ B b by simp [bB])
  let E (k : Bool) := Mixed v ρ B (if k then d else c)
  have he : TwoColour (sources v ρ B) E := two_colour s o hc
  have toA (k : Bool) : E k j a ∧ E k b j ∧ E k a b :=
    ⟨(tri k).2.2,(tri k).2.1,(tri k).1⟩
  have toB (k : Bool) : E k a b ∧ E k j a ∧ E k b j :=
    ⟨(tri k).1,(tri k).2.2,(tri k).2.1⟩
  have toj (k : Bool) : E k b j ∧ E k a b ∧ E k j a :=
    ⟨(tri k).2.1,(tri k).1,(tri k).2.2⟩
  have nAtJ : ¬Walk (Edge v ρ B) a tJ :=
    fun pth => aj (only_origin he toA false (show E false a a from ⟨ha,ha,u,tJ,jn,pth,reqJ⟩))
  have nJtA : ¬Walk (Edge v ρ B) j tA :=
    fun pth => aj (only_origin he toB true (show E true j b from ⟨hj,hb,w,tA,an,pth,reqA⟩)).symm
  have nJtB : ¬Walk (Edge v ρ B) j tB :=
    fun pth => bj (only_origin he toj false (show E false j j from ⟨hj,hj,y,tB,bn,pth,reqB⟩)).symm
  have nBtA : ¬Walk (Edge v ρ B) b tA :=
    fun pth => ab (only_origin he toB true (show E true b b from ⟨hb,hb,w,tA,an,pth,reqA⟩)).symm
  intro i inr
  by_contra! win
  obtain ⟨r,rn,rs,ri⟩ := ordinary_origin (o.clear s) inr
  rcases s.form r rn with ⟨q,qC,rB⟩ | ⟨hcard,_⟩
  · obtain ⟨highA,_,bareA⟩ :=
      actual_high_bare s.flip o pr nn no hc tri.flip ab aj bj hb an reqA
    obtain ⟨_,_,bareJ⟩ := actual_high_bare s o pr nn no hc tri ab aj bj ha jn reqJ
    have qY : q ≠ y := fun e => qC (e.symm ▸ yc)
    obtain ⟨hr,hR⟩ := s.bare_budget nn (o.clear s) no rn rs rB yc qY
    have hwin : value v tA (B tA) ≤ value v tA {h,d} := by
      have w' := reqA.2
      rw [v_two v tA wD] at w'
      rw [v_two v tA s.flip.ch.symm]
      exact w'.le.trans (add_le_add (highA.2 w wc) le_rfl)
    apply no
    refine s.fill3 nn (o.clear s) rn hj.1 ha.1 inr jn an ri pj pa
      (Or.inr (bareJ r q rn rs rB qC)) (Or.inr (bareA r q rn rs rB qC))
      (Or.inl nAtJ) hr win.le reqJ.2.le hwin ?_ hR
      (s.safe_pair hr zc xc zx) (s.safe_pair hr uc s.pc uC)
      (s.safe_pair hr s.peak.1 s.pd s.flip.ch.symm)
    intro g
    rw [rB,jB,aB,mark_one,mark_two xy,mark_two uz,mark_two qY,
      mark_two zx,mark_two uC,mark_two s.flip.ch.symm]
    omega
  · have rsrc : PairSource v ρ B r := ⟨rn,rs,hcard⟩
    have hr := mem_sources.mpr rsrc
    rw [cycle_sources s hc tri ab aj bj,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with h | h | h
    · subst r
      refine o.ban2 s hj.1 ha.1 jn inr pj ri nAtJ yc s.pd
        (s.flip.apart (i:=j) (by simp [jB])) (packet_pair uc s.pc uC)
        (packet_pair zc xc zx) reqJ.2 win ?_
      intro g
      rw [jB,aB,mark_two xy,mark_two uz,mark_two uC,mark_two zx]
      omega
    · subst r
      refine o.ban3 s hb.1 hj.1 ha.1 inr jn an ri pj pa
        (Or.inr (fun pth => bj (only_origin he toA false (show E false b a from ⟨hb,ha,u,tJ,jn,pth,reqJ⟩))))
        (Or.inr nBtA) (Or.inr nJtA)
        yc fc yf (packet_pair zc xc zx) (packet_pair uc s.pc uC)
        (packet_pair wc s.pd wD) win reqJ.2 reqA.2 ?_
      intro g
      rw [bB,jB,aB,mark_two wf,mark_two xy,mark_two uz,
        mark_two zx,mark_two uC,mark_two wD]
      omega
    · subst r
      refine o.ban3 s hj.1 ha.1 hb.1 inr an bn ri pa pb
        (Or.inr nJtA) (Or.inr nJtB)
        (Or.inl nBtA)
        uc fc uf (packet_pair zc xc zx) (packet_pair wc s.pd wD)
        (packet_pair yc s.pc yC) win reqA.2 reqB.2 ?_
      intro g
      rw [jB,aB,bB,mark_two xy,mark_two uz,mark_two wf,
        mark_two zx,mark_two wD,mark_two yC]
      omega

#print axioms backward_mate_paid
#print axioms forward_mate_paid
end EFXNPlusFive.Homogeneous.ProtectedStop
