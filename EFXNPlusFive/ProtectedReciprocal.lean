import EFXNPlusFive.ProtectedDanger

/-! Forward and reciprocal cross requests at a genuine live triangle.
The bare case replaces only an offered arm by h at its actual
high buyer; the omitted root keeps its own physical packet. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {ρ a b j : I} {B : I → Finset G}
variable {h c d : G} {p : I → ℕ}

set_option maxHeartbeats 700000 in
theorem forward_only (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    {u z x y v' q : G} (aB : B a = {u,z}) (bB : B b = {x,y}) (jB : B j = {v',q})
    (uz : u ≠ z) (xy : x ≠ y) (vq : v' ≠ q)
    {tA tB : I} (an : tA ≠ ρ) (bn : tB ≠ ρ)
    (pa : Walk (Edge v ρ B) a tA) (pb : Walk (Edge v ρ B) b tB)
    (reqA : Request v B c x b tA) (reqB : Request v B d v' j tB)
    {i r : I} (inr : i ≠ ρ) (rn : r ≠ ρ) (rs : Source v ρ B r)
    (path : Walk (Edge v ρ B) r i) (win : value v i (B i) < value v i {u,y}) :
    r = a := by
  classical
  have ha := (tri false).1.1
  have hb := (tri false).2.1.1
  have hj := (tri false).2.2.1
  obtain ⟨uc,zc,_,_,_,_,_,_⟩ := s.pair_info ha.1 aB uz
  obtain ⟨xc,yc,_,_,xC,_,_,_⟩ := s.pair_info hb.1 bB xy
  obtain ⟨vc,qc,_,_,_,_,vD,_⟩ := s.pair_info hj.1 jB vq
  have uy := s.no_cross ab (show u ∈ B a by simp [aB]) (show y ∈ B b by simp [bB])
  have zq := s.no_cross aj (show z ∈ B a by simp [aB]) (show q ∈ B j by simp [jB])
  have zD := s.flip.apart (show z ∈ B a by simp [aB])
  let E (k : Bool) := Mixed v ρ B (if k then d else c)
  have model : TwoColour (sources v ρ B) E := two_colour s o hc
  have orientB (k : Bool) : E k a b ∧ E k j a ∧ E k b j :=
    ⟨(tri k).1,(tri k).2.2,(tri k).2.1⟩
  have orientJ (k : Bool) : E k b j ∧ E k a b ∧ E k j a :=
    ⟨(tri k).2.1,(tri k).1,(tri k).2.2⟩
  have nJtA : ¬Walk (Edge v ρ B) j tA := fun h =>
    aj (only_origin model orientB false (show E false j b from ⟨hj,hb,x,tA,an,h,reqA⟩)).symm
  have nJtB : ¬Walk (Edge v ρ B) j tB :=
    o.no_self s.flip hj.1 bn jB vq reqB.2
  have nAtB : ¬Walk (Edge v ρ B) a tB := fun h =>
    ab (only_origin model orientJ true (show E true a j from ⟨ha,hj,v',tB,bn,h,reqB⟩))
  have nBtA : ¬Walk (Edge v ρ B) b tA :=
    o.no_self s hb.1 an bB xy reqA.2
  rcases s.form r rn with ⟨g,gC,rB⟩ | ⟨hcard,_⟩
  · exfalso
    obtain ⟨_,_,bareA⟩ := actual_high_bare s o pr nn no hc tri ab aj bj hb an reqA
    obtain ⟨highB,_,bareB⟩ := actual_high_bare s.flip o pr nn no hc tri.flip ab aj bj hj bn reqB
    have gz : g ≠ z := fun e => gC (e.symm ▸ zc)
    obtain ⟨hrR,hR⟩ := s.bare_budget nn (o.clear s) no rn rs rB zc gz
    have gainB : value v tB (B tB) ≤ value v tB {h,d} := by
      have hreq := reqB.2
      rw [v_two v tB vD] at hreq
      rw [v_two v tB s.flip.ch.symm]
      exact hreq.le.trans (add_le_add (highB.2 v' vc) le_rfl)
    apply no
    refine s.fill3 nn (o.clear s) rn ha.1 hb.1 inr an bn path pa pb
      (Or.inr (bareA r g rn rs rB gC)) (Or.inr (bareB r g rn rs rB gC))
      (Or.inr nAtB) hrR win.le reqA.2.le gainB ?_ hR
      (s.safe_pair hrR uc yc uy) (s.safe_pair hrR xc s.pc xC)
      (s.safe_pair hrR s.peak.1 s.pd s.flip.ch.symm)
    intro k
    rw [rB,aB,bB,mark_one,mark_two uz,mark_two xy,mark_two gz,mark_two uy,
        mark_two xC,mark_two s.flip.ch.symm]
    omega
  · have hm := mem_sources.mpr (show PairSource v ρ B r from ⟨rn,rs,hcard⟩)
    rw [cycle_sources s hc tri ab aj bj,mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with rfl | hrb | hrj
    · rfl
    · subst r
      exfalso
      refine o.ban2 s ha.1 hb.1 an inr pa path nBtA zc s.pd zD
        (packet_pair xc s.pc xC) (packet_pair uc yc uy) reqA.2 win ?_
      intro k
      rw [aB,bB,mark_two uz,mark_two xy,mark_two xC,mark_two uy]
      omega
    · subst r
      exfalso
      refine o.ban3 s hj.1 ha.1 hb.1 inr an bn path pa pb
        (Or.inr nJtA) (Or.inr nJtB) (Or.inr nAtB) zc qc zq
        (packet_pair uc yc uy) (packet_pair xc s.pc xC) (packet_pair vc s.pd vD)
        win reqA.2 reqB.2 ?_
      intro k
      rw [jB,aB,bB,mark_two vq,mark_two uz,mark_two xy,mark_two uy,mark_two xC,mark_two vD]
      omega

set_option maxHeartbeats 650000 in
/-- A genuinely dangerous forward cross and its reciprocal cannot
both have strict buyers in the same actual selection. -/
theorem reciprocal_not_both (s : Deck v C h ρ B c d)
    (o : Optimal v C h ρ B p) (pr : Priority v C h p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    {u z x y v' q : G} (aB : B a = {u,z}) (bB : B b = {x,y}) (jB : B j = {v',q})
    (uz : u ≠ z) (xy : x ≠ y) (vq : v' ≠ q)
    {tA tB tJ : I} (an : tA ≠ ρ) (bn : tB ≠ ρ) (jn : tJ ≠ ρ)
    (pa : Walk (Edge v ρ B) a tA) (pb : Walk (Edge v ρ B) b tB)
    (pj : Walk (Edge v ρ B) j tJ)
    (reqA : Request v B c x b tA) (reqB : Request v B d v' j tB)
    (reqJ : Request v B c u a tJ)
    {i l : I} (inr : i ≠ ρ) (lnr : l ≠ ρ)
    (fore : value v i (B i) < value v i {u,y})
    (back : value v l (B l) < value v l {x,z}) : False := by
  classical
  have ha := (tri false).1.1
  have hb := (tri false).2.1.1
  have hj := (tri false).2.2.1
  obtain ⟨uc,zc,_,_,uC,_,_,_⟩ := s.pair_info ha.1 aB uz
  obtain ⟨xc,yc,_,_,_,_,_,_⟩ := s.pair_info hb.1 bB xy
  obtain ⟨vc,qc,_,_,_,_,vD,_⟩ := s.pair_info hj.1 jB vq
  have uy := s.no_cross ab (show u ∈ B a by simp [aB]) (show y ∈ B b by simp [bB])
  have xz := s.no_cross ab.symm (show x ∈ B b by simp [bB]) (show z ∈ B a by simp [aB])
  have yq := s.no_cross bj (show y ∈ B b by simp [bB]) (show q ∈ B j by simp [jB])
  let E (k : Bool) := Mixed v ρ B (if k then d else c)
  have model : TwoColour (sources v ρ B) E := two_colour s o hc
  have toA (k : Bool) : E k j a ∧ E k b j ∧ E k a b :=
    ⟨(tri k).2.2,(tri k).2.1,(tri k).1⟩
  have toJ (k : Bool) : E k b j ∧ E k a b ∧ E k j a :=
    ⟨(tri k).2.1,(tri k).1,(tri k).2.2⟩
  have nAtB : ¬Walk (Edge v ρ B) a tB := fun h =>
    ab (only_origin model toJ true (show E true a j from ⟨ha,hj,v',tB,bn,h,reqB⟩))
  have nAtJ : ¬Walk (Edge v ρ B) a tJ :=
    o.no_self s ha.1 jn aB uz reqJ.2
  have nBtJ : ¬Walk (Edge v ρ B) b tJ :=
    fun h => bj (only_origin model toA false (show E false b a from ⟨hb,ha,u,tJ,jn,h,reqJ⟩))
  have nJtB : ¬Walk (Edge v ρ B) j tB := o.no_self s.flip hj.1 bn jB vq reqB.2
  have foreOnly (r : I) (rn : r ≠ ρ) (rs : Source v ρ B r)
      (ri : Walk (Edge v ρ B) r i) : r = a :=
    forward_only s o pr nn no hc tri ab aj bj aB bB jB uz xy vq an bn pa pb reqA reqB inr rn rs ri fore
  obtain ⟨a₀,a₀n,a₀s,a₀i⟩ := ordinary_origin (o.clear s) inr
  have actualA : Walk (Edge v ρ B) a i := (foreOnly a₀ a₀n a₀s a₀i) ▸ a₀i
  have nBi : ¬Walk (Edge v ρ B) b i := fun w => ab (foreOnly b hb.1 hb.2.1 w).symm
  have nJi : ¬Walk (Edge v ρ B) j i := fun w => aj (foreOnly j hj.1 hj.2.1 w).symm
  have nAl : ¬Walk (Edge v ρ B) a l := by
    intro al
    refine o.ban3 s ha.1 hb.1 hj.1 lnr bn jn al pb pj
      (Or.inr nAtB) (Or.inr nAtJ) (Or.inr nBtJ) yc qc yq
      (packet_pair xc zc xz) (packet_pair vc s.pd vD) (packet_pair uc s.pc uC)
      back reqB.2 reqJ.2 ?_
    intro g
    rw [aB,bB,jB,mark_two uz,mark_two xy,mark_two vq,mark_two xz,mark_two vD,mark_two uC]
    omega
  obtain ⟨r,rn,rs,rl⟩ := ordinary_origin (o.clear s) lnr
  rcases s.form r rn with ⟨g,gC,rB⟩ | ⟨hpair,_⟩
  · obtain ⟨highB,_,bareB⟩ := actual_high_bare s.flip o pr nn no hc tri.flip ab aj bj hj bn reqB
    have nrA : r ≠ a := by
      intro heq
      have hm := ha.2.2
      rw [← heq,rB,card_singleton] at hm
      omega
    have nri : ¬ Walk (Edge v ρ B) r i := fun w => nrA (foreOnly r rn rs w)
    have gC' : g ≠ c := fun e => gC (e.symm ▸ s.pc)
    obtain ⟨hr,hR⟩ := s.bare_budget nn (o.clear s) no rn rs rB s.pc gC'
    have gainB : value v tB (B tB) ≤ value v tB {h,d} := by
      have hw := reqB.2
      rw [v_two v tB vD] at hw
      rw [v_two v tB s.flip.ch.symm]
      exact hw.le.trans (add_le_add (highB.2 v' vc) le_rfl)
    apply no
    refine s.fill3 nn (o.clear s) ha.1 rn hb.1 inr lnr bn actualA rl pb
      (Or.inl nri) (Or.inl nBi) (Or.inr (bareB r g rn rs rB gC))
      hr fore.le back.le gainB ?_ hR
      (s.safe_pair hr uc yc uy) (s.safe_pair hr xc zc xz) (s.safe_pair hr s.peak.1 s.pd s.flip.ch.symm)
    intro f
    rw [aB,bB,rB,mark_two uz,mark_two xy,mark_one,
      mark_two gC',mark_two uy,mark_two xz,mark_two s.flip.ch.symm]
    omega
  · have hr := mem_sources.mpr (show PairSource v ρ B r from ⟨rn,rs,hpair⟩)
    rw [cycle_sources s hc tri ab aj bj,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with heq | heq | heq
    · subst r
      exact nAl rl
    · subst r
      refine o.ban2 s ha.1 hb.1 inr lnr actualA rl nBi s.pc s.pd s.cd
        (packet_pair uc yc uy) (packet_pair xc zc xz) fore back ?_
      intro g
      rw [aB,bB,mark_two uz,mark_two xy,mark_two uy,mark_two xz]
      omega
    · subst r
      refine o.ban3 s ha.1 hj.1 hb.1 inr lnr bn actualA rl pb
        (Or.inl nJi) (Or.inl nBi) (Or.inr nJtB) qc s.pc (s.apart (i:=j) (by simp [jB]))
        (packet_pair uc yc uy) (packet_pair xc zc xz) (packet_pair vc s.pd vD)
        fore back reqB.2 ?_
      intro g
      rw [aB,jB,bB,mark_two uz,mark_two vq,mark_two xy,mark_two uy,mark_two xz,mark_two vD]
      omega

#print axioms reciprocal_not_both
#print axioms forward_only
end EFXNPlusFive.Homogeneous.ProtectedStop
