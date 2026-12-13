import EFXNPlusFive.ProtectedHighBuyers
import EFXNPlusFive.ProtectedFloor

/-! A low paired root with a completely paid neighbouring triple admits
a literal completion. The selected low receipt is allowed to decline to
its true individual maximum, while all physical deletion heads stay paid. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet CommonTopRepair

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {ρ a b j : I} {B : I → Finset G}
variable {h c d : G} {p : I → ℕ}

set_option maxHeartbeats 1000000 in
theorem paid_neighbour (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    {u z x y v' q : G} {i k : I}
    (ea : B a = {u,z}) (eb : B b = {x,y}) (ej : B j = {v',q})
    (uz : u ≠ z) (xy : x ≠ y) (vq : v' ≠ q)
    (top : Top v C a u)
    (inr : i ≠ ρ) (kn : k ≠ ρ)
    (ji : Walk (Edge v ρ B) j i) (bk : Walk (Edge v ρ B) b k)
    (ui : Request v B d u a i) (vk : Request v B c v' j k)
    (side : Bool)
    (hA : Heads v a (if side then {x,y,z} else {v',q,z}) (v a u))
    (guard : ∀ r, r ≠ ρ → r ≠ a →
      Heads v r (if side then {x,y,z} else {v',q,z}) (value v r (B r))) :
    ∃ A : OwnerMap I G, IsEFX v A := by
  have ha := (tri false).1.1
  have hb := (tri false).2.1.1
  have hj := (tri false).2.2.1
  obtain ⟨uc,zc,_,_,uC,_,uD,_⟩ := s.pair_info ha.1 ea uz
  obtain ⟨xc,yc,_,_,_,_,_,_⟩ := s.pair_info hb.1 eb xy
  obtain ⟨vc,qc,_,_,vC,_,_,_⟩ := s.pair_info hj.1 ej vq
  have zx := s.no_cross ab (show z ∈ B a by simp [ea]) (show x ∈ B b by simp [eb])
  have zy := s.no_cross ab (show z ∈ B a by simp [ea]) (show y ∈ B b by simp [eb])
  have zv := s.no_cross aj (show z ∈ B a by simp [ea]) (show v' ∈ B j by simp [ej])
  have zq := s.no_cross aj (show z ∈ B a by simp [ea]) (show q ∈ B j by simp [ej])
  have uq := s.no_cross aj (show u ∈ B a by simp [ea]) (show q ∈ B j by simp [ej])
  have highI := high_buyers s o pr nn no hc tri ab aj bj true hj ha inr ji ui
  have hiWin : value v i (B i) ≤ value v i {h,d} := by
    have hw := ui.2
    rw [v_two v i uD] at hw
    rw [v_two v i s.flip.ch.symm]
    exact hw.le.trans (add_le_add (highI.2 u uc) le_rfl)
  have noBa : ¬ Walk (Edge v ρ B) b a := fun w => ab (source_only ha.2.1 w).symm
  have noJa : ¬ Walk (Edge v ρ B) j a := fun w => aj (source_only ha.2.1 w).symm
  have noJk := o.no_self s hj.1 kn ej vq vk.2
  let T : Finset G := if side then {x,y,z} else {v',q,z}
  have paid (r : I) (hr : r ≠ ρ) :
      Heads v r T (if r = a then v a u else value v r (B r)) := by
    by_cases ra : r = a
    · subst r; simpa [T] using hA
    · simpa [T,ra] using guard r hr ra
  by_cases quiet : Heads v ρ T (v ρ h)
  · let F (r : I) := if r = ρ then value v ρ {h,c} else if r = a then v a u else value v r (B r)
    have Fpaid (r : I) (q : G) (hqc : q ∈ C) : v r q ≤ F r := by
      by_cases rr : r = ρ
      · subst r
        simpa [F] using (s.peak.2 _ hqc).trans (in_packet nn ρ (by simp))
      by_cases ra : r = a
      · subst r; simpa [F,ha.1] using top.2 q hqc
      · simpa [F,rr,ra] using s.paid r q hqc
    have Fkeep (r : I) (hr : r ≠ ρ) : F r ≤ value v r (B r) := by
      by_cases ra : r = a
      · subst r
        have h := s.paid a u uc
        simpa [F,ha.1] using h
      · simp [F,hr,ra]
    have FP : F ρ ≤ value v ρ {h,c} := by simp [F]
    have Fau : F a ≤ value v a {u,d} := by
      simpa [F,ha.1] using (in_packet nn a (show u ∈ ({u,d} : Finset G) by simp))
    have TR : Safe v F T := by
      intro r e he
      by_cases rr : r = ρ
      · subst r
        have hv : v ρ h ≤ value v ρ {h,c} := in_packet nn ρ (by simp)
        simpa [F] using (quiet e he).trans hv
      · simpa [F,rr] using paid r rr e he
    have haSafe : Safe v F {u,d} := safe_two uD (fun i => Fpaid i u uc) (fun i => Fpaid i d s.pd)
    have hR : Safe v F {h,c} := safe_two s.ch.symm
      (fun i => Fpaid i h s.peak.1) (fun i => Fpaid i c s.pc)
    have hJ : Safe v F (B j) := safe_packet_floor nn s.peak.1 Fpaid (s.form _ hj.1)
    have hB : Safe v F (B b) := safe_packet_floor nn s.peak.1 Fpaid (s.form _ hb.1)
    cases side
    · have ft : F j ≤ value v j T := (Fkeep j hj.1).trans
        (v_mono v nn _ (by rw [ej]; simp [T]))
      refine s.fill3_floor nn (o.clear s) ha.1 hb.1 hj.1 ha.1 hb.1 hj.1
        (show Walk (Edge v ρ B) a a from .refl) (show Walk (Edge v ρ B) b b from .refl)
        (show Walk (Edge v ρ B) j j from .refl)
        (Or.inl noBa) (Or.inl noJa) (Or.inl (fun e => bj (source_only hb.2.1 e).symm))
        F Fpaid Fkeep FP Fau (Fkeep b hb.1) ft ?_ hR haSafe hB TR
      intro g
      rw [show T = {v',q,z} from rfl,ea,ej,mark_two s.ch.symm,mark_two uD,
        mark_three vq zv.symm zq.symm,mark_two uz,mark_two vq]
      omega
    · have ft : F b ≤ value v b T := (Fkeep b hb.1).trans
        (v_mono v nn _ (by rw [eb]; simp [T]))
      refine s.fill3_floor nn (o.clear s) ha.1 hb.1 hj.1 ha.1 hb.1 hj.1
        (show Walk (Edge v ρ B) a a from .refl) (show Walk (Edge v ρ B) b b from .refl)
        (show Walk (Edge v ρ B) j j from .refl)
        (Or.inl noBa) (Or.inl noJa) (Or.inl (fun e => bj (source_only hb.2.1 e).symm))
        F Fpaid Fkeep FP Fau ft (Fkeep j hj.1) ?_ hR haSafe TR hJ
      intro g
      rw [show T = {x,y,z} from rfl,ea,eb,mark_two s.ch.symm,mark_two uD,
        mark_three xy zx.symm zy.symm,mark_two uz,mark_two xy]
      omega
  · unfold Heads at quiet
    push Not at quiet
    obtain ⟨e,he,hbig⟩ := quiet
    have hT : v ρ h ≤ value v ρ T := hbig.le.trans (mono_value nn ρ (erase_subset e T))
    let F (r : I) := if r = ρ then value v ρ T else if r = a then v a u else value v r (B r)
    have Fpaid (r : I) (q : G) (hqc : q ∈ C) : v r q ≤ F r := by
      by_cases rr : r = ρ
      · subst r
        simpa [F] using (s.peak.2 _ hqc).trans hT
      by_cases ra : r = a
      · subst r; simpa [F,ha.1] using top.2 q hqc
      · simpa [F,rr,ra] using s.paid r q hqc
    have Fkeep (r : I) (hr : r ≠ ρ) : F r ≤ value v r (B r) := by
      by_cases ra : r = a
      · subst r; simpa [F,ha.1] using s.paid a u uc
      · simp [F,hr,ra]
    have TR : Safe v F T := by
      intro r e he'
      by_cases rr : r = ρ
      · subst r; simpa [F] using mono_value nn ρ (erase_subset e T)
      · simpa [F,rr] using paid r rr e he'
    have hi' : F i ≤ value v i {h,d} := (Fkeep i inr).trans hiWin
    have hD : Safe v F {h,d} := safe_two s.flip.ch.symm
      (fun r => Fpaid r h s.peak.1) (fun r => Fpaid r d s.pd)
    cases side
    · have hAu : F a ≤ value v a {u,c} := by
        simpa [F,ha.1] using (in_packet nn a (show u ∈ ({u,c} : Finset G) by simp))
      refine s.fill3_floor nn (o.clear s) ha.1 hb.1 hj.1 ha.1 hb.1 inr
        (show Walk (Edge v ρ B) a a from .refl) (show Walk (Edge v ρ B) b b from .refl) ji
        (Or.inl noBa) (Or.inl noJa) (Or.inl (fun e => bj (source_only hb.2.1 e).symm))
        F Fpaid Fkeep (by simp [F]) hAu (Fkeep b hb.1) hi' ?_ TR
        (safe_two uC (fun r => Fpaid r u uc) (fun r => Fpaid r c s.pc))
        (safe_packet_floor nn s.peak.1 Fpaid (s.form _ hb.1)) hD
      intro g
      rw [show T = {v',q,z} from rfl,ea,ej,mark_three vq zv.symm zq.symm,
        mark_two uC,mark_two s.flip.ch.symm,mark_two uz,mark_two vq]
      omega
    · have hAu : F a ≤ value v a {u,q} := by
        simpa [F,ha.1] using (in_packet nn a (show u ∈ ({u,q} : Finset G) by simp))
      have kw : F k ≤ value v k {v',c} := (Fkeep k kn).trans vk.2.le
      refine s.fill3_floor nn (o.clear s) ha.1 hb.1 hj.1 ha.1 kn inr
        (show Walk (Edge v ρ B) a a from .refl) bk ji
        (Or.inl noBa) (Or.inl noJa) (Or.inl noJk) F Fpaid Fkeep (by simp [F])
        hAu kw hi' ?_ TR (safe_two uq (fun r => Fpaid r u uc) (fun r => Fpaid r q qc))
        (safe_two vC (fun r => Fpaid r v' vc) (fun r => Fpaid r c s.pc)) hD
      intro g
      rw [show T = {x,y,z} from rfl,ea,eb,ej,mark_three xy zx.symm zy.symm,
        mark_two uq,mark_two vC,mark_two s.flip.ch.symm,mark_two uz,mark_two xy,mark_two vq]
      omega

#print axioms paid_neighbour
end EFXNPlusFive.Homogeneous.ProtectedStop
