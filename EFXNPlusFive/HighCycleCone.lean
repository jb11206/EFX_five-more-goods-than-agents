import EFXNPlusFive.HighCycleBroad

/-! Broad-target triple bounds at the reserve and the original
whole-path cones. Every direction uses an actual complementary offer. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet
set_option linter.unusedSectionVars false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t a w : I} {B : I → Finset G}
  {h c d u b x y f z g l m q : G} {T R P Q Y : Finset G} {p : I → ℕ}

open Single

namespace BroadFrame
variable (s : BroadFrame v C h ρ B c d p i k j u b x y f z)
include s

theorem trial_i (it : Walk (Edge v ρ B) i t)
    (lc : l ∈ C) (lh : l ≠ h)
    (bal : ∀ g, mark T g + bit l g = bit x g + bit y g + bit b g + bit z g)
    (paid : Paid v ρ B T) (cap : ∀ g ∈ T, value v ρ (T.erase g) ≤ v ρ h) :
    value v t T < v t h := by
  by_contra! win
  have hi := high_cone s.deck s.opt s.pr s.nn s.no s.hc s.tri s.ik s.ij s.kj s.highI
    (walk_away it s.inr) it
  obtain ⟨w,fw⟩ := s.V
  obtain ⟨r,ur⟩ := s.U
  have hr := in_packet s.nn ρ (show h ∈ ({h,l} : Finset G) by simp)
  have safe : Safe v (cost v ρ B {h,l}) T := by
    intro a g gt
    exact lift_cost ((cap _ gt).trans hr) (fun j jn => paid j jn g gt) a
  have pay : ∀ g ∈ C, v t g ≤ value v t T := fun _ gc => (hi.2 _ gc).trans win
  apply s.no
  refine three_test s.deck s.nn s.clear s.inr s.knr s.jnr it fw.path ur.path
    (Or.inr (fw.avoids s.srcI s.ik)) (Or.inr (ur.avoids s.srcI s.ij))
    (Or.inr (ur.avoids s.srcK s.kj)) hr pay fw.req.2.le ur.req.2.le ?_
    (s.deck.safe_pair hr s.deck.peak.1 lc lh.symm) safe ?_
    (pair_pkt s.fC s.deck.pc s.fc) (pair_pkt s.uC s.deck.pd s.ud)
  · intro g
    rw [s.frame_stock,mark_two lh.symm,mark_two s.fc,mark_two s.ud]
    have := bal g
    omega
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · simpa [lh.symm,v_one] using pay _ lc
    · simpa [erase_insert_of_ne lh.symm,v_one] using win

theorem cone (dt : Debt v C ρ B h x y b z l T) (path : Walk (Edge v ρ B) i t) :
    value v t T < v t h :=
  s.trial_i path dt.active dt.away dt.stock dt.paid dt.cap

theorem low_debt (dt : Debt v C ρ B h x y b z l T) : value v i T < v i h :=
  s.cone dt .refl

theorem reserve (dt : Debt v C ρ B h x y b z l T) : value v ρ T < v ρ h := by
  by_contra! hr
  obtain ⟨w,fw⟩ := s.V
  obtain ⟨r,ur⟩ := s.U
  have pay := pay_top s.nn s.highI (show h ∈ ({h,l} : Finset G) by simp)
  apply s.no
  refine three_test s.deck s.nn s.clear s.inr s.knr s.jnr
    (show Walk (Edge v ρ B) i i from .refl) fw.path ur.path
    (Or.inr (fw.avoids s.srcI s.ik)) (Or.inr (ur.avoids s.srcI s.ij))
    (Or.inr (ur.avoids s.srcK s.kj)) hr pay fw.req.2.le ur.req.2.le ?_
    (dt.paid.reserve s.nn) (s.deck.safe_pair hr s.deck.peak.1 dt.active dt.away.symm) ?_
    (pair_pkt s.fC s.deck.pc s.fc) (pair_pkt s.uC s.deck.pd s.ud)
  · intro g
    rw [s.frame_stock,mark_two dt.away.symm,mark_two s.fc,mark_two s.ud]
    have := dt.stock g
    omega
  · exact fun g _ => (v_mono v s.nn i (erase_subset g T)).trans
      ((s.low_debt dt).le.trans (pay _ s.highI.1))

theorem test_j (dt : Debt v C ρ B h x y b z l T)
    (jt : Walk (Edge v ρ B) j t)
    (it' : Walk (Edge v ρ B) i a)
    (nja : ¬Walk (Edge v ρ B) j a)
    (gain : value v a (B a) ≤ value v a P) (pk : Packet C P)
    (qc : q ∈ C) (qh : q ≠ h)
    (bal : ∀ g, mark T g + bit q g + bit f g + bit c g + mark P g =
      mark (B j) g + mark (B k) g + mark (B i) g + bit c g + bit d g) :
    value v t T < v t h := by
  by_contra! haveT
  have high := high_cone s.deck s.opt s.pr s.nn s.no s.hc s.tri.rotate.rotate
    s.ij.symm s.kj.symm s.ik s.highJ (walk_away jt s.jnr) jt
  have pay : ∀ m ∈ C, v t m ≤ value v t T := fun _ mc => (high.2 _ mc).trans haveT
  have hr := in_packet s.nn ρ (show h ∈ ({h,q} : Finset G) by simp)
  obtain ⟨w,fw⟩ := s.V
  apply s.no
  refine three_test s.deck s.nn s.clear s.jnr s.knr s.inr jt fw.path it'
    (Or.inr (fw.avoids s.srcJ s.kj.symm)) (Or.inr nja)
    (Or.inl (fw.avoids s.srcI s.ik))
    hr pay fw.req.2.le gain ?_ (s.deck.safe_pair hr s.deck.peak.1 qc qh.symm)
    (fun r g gt => lift_cost ((dt.cap g gt).trans hr) (fun m mn => dt.paid m mn g gt) r)
    ?_ (pair_pkt s.fC s.deck.pc s.fc) pk
  · intro g
    rw [mark_two qh.symm,mark_two s.fc]
    have := bal g
    omega
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · simpa [qh.symm,v_one] using pay _ qc
    · simpa [erase_insert_of_ne qh.symm,v_one] using haveT

theorem j_U (jt : Walk (Edge v ρ B) j t) : value v t {x,y,z} < v t h := by
  refine s.test_j s.debtU jt (show Walk (Edge v ρ B) i i from .refl)
    (fun ji => s.ij.symm (source_only s.srcI.2.1 ji)) (show value v i (B i) ≤ value v i (B i) from le_rfl)
    (s.deck.form _ s.inr) s.deck.pd s.deck.flip.ch ?_
  intro g
  rw [s.Xj,s.Xk,mark_three s.xy s.xz s.yz,mark_two s.fz,mark_two s.xy]
  omega


theorem j_N_if (ax : PhysicalOffer v C h ρ B d i k x a)
    (jt : Walk (Edge v ρ B) j t) : value v t {y,b,z} < v t h := by
  refine s.test_j s.debtN jt ax.path
    (ax.avoids s.srcJ s.ij.symm) ax.req.2.le
    (pair_pkt s.xC s.deck.pd s.xd) s.uC s.uh ?_
  intro g
  rw [s.Xj,s.Xk,s.Xi,mark_three s.by'.symm s.yz s.bz,mark_two s.fz,
    mark_two s.xy,mark_two s.ub,mark_two s.xd]
  omega

theorem k_N_if (xw : PhysicalOffer v C h ρ B c i k x a)
    (kt : Walk (Edge v ρ B) k t) : value v t {y,b,z} < v t h := by
  by_contra! expensive
  have high := high_cone s.deck s.opt s.pr s.nn s.no s.hc s.tri.rotate
    s.kj s.ik.symm s.ij.symm s.highK (walk_away kt s.knr) kt
  have pay : ∀ g ∈ C, v t g ≤ value v t {y,b,z} := fun _ gc => (high.2 _ gc).trans expensive
  obtain ⟨r,ur⟩ := s.U
  have hr := in_packet s.nn ρ (show h ∈ ({h,f} : Finset G) by simp)
  apply s.no
  refine three_test s.deck s.nn s.clear s.knr s.inr s.jnr kt xw.path ur.path
    (Or.inr (xw.avoids s.srcK s.ik.symm)) (Or.inr (ur.avoids s.srcK s.kj))
    (Or.inr (ur.avoids s.srcI s.ij))
    hr pay xw.req.2.le ur.req.2.le ?_ (s.deck.safe_pair hr s.deck.peak.1 s.fC s.fh.symm)
    (fun i g gt => lift_cost ((s.debtN.cap g gt).trans hr) (fun m mn => s.paidN m mn g gt) i)
    ?_ (pair_pkt s.xC s.deck.pc s.xc) (pair_pkt s.uC s.deck.pd s.ud)
  · intro g
    rw [s.Xi,s.Xk,s.Xj,mark_three s.by'.symm s.yz s.bz,mark_two s.fh.symm,mark_two s.xc,
      mark_two s.ud,mark_two s.ub,mark_two s.xy,mark_two s.fz]
    omega
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · simpa [s.fh.symm,v_one] using pay _ s.fC
    · simpa [erase_insert_of_ne s.fh.symm,v_one] using pay _ s.deck.peak.1


theorem reverse (si : Sole v ρ B c d i) (sj : Sole v ρ B c d j) :
    BroadFrame v C h ρ B d c p i k j u b x y f z := by
  obtain ⟨l,hl⟩ := si
  obtain ⟨m,hm⟩ := sj
  obtain ⟨_,u₁⟩ := s.U
  obtain ⟨_,f₁⟩ := s.V
  obtain ⟨u',a,u₂⟩ := s.rotate.rotate.offer
  obtain ⟨f',w,f₂⟩ := s.rotate.flip.offer
  have eu : u' = u := (hl _ _ u₂.tn (Or.inl u₂.req)).trans (hl _ _ u₁.tn (Or.inr u₁.req)).symm
  have ef : f' = f := (hm _ _ f₂.tn (Or.inr f₂.req)).trans (hm _ _ f₁.tn (Or.inl f₁.req)).symm
  refine ⟨s.flip,s.Xi,s.Xk,s.Xj,s.highI,s.highK,s.highJ,s.gen,?_,⟨a,eu ▸ u₂⟩,⟨w,ef ▸ f₂⟩⟩
  rintro ⟨r,o⟩
  exact s.bk ⟨r,fun _ _ tn req => o _ _ tn req.symm⟩

theorem j_N (si : Sole v ρ B c d i) (sj : Sole v ρ B c d j)
    (jt : Walk (Edge v ρ B) j t) : value v t {y,b,z} < v t h := by
  obtain ⟨a,an,req|req⟩ := s.ox
  · exact (s.reverse si sj).j_N_if (s.witness an req) jt
  · exact s.j_N_if (s.flip.witness an req) jt

theorem k_N (si : Sole v ρ B c d i) (sj : Sole v ρ B c d j)
    (kt : Walk (Edge v ρ B) k t) : value v t {y,b,z} < v t h := by
  obtain ⟨a,an,req|req⟩ := s.ox
  · exact s.k_N_if (s.witness an req) kt
  · exact (s.reverse si sj).k_N_if (s.flip.witness an req) kt

end BroadFrame
end EFXNPlusFive.Homogeneous.ProtectedStop
