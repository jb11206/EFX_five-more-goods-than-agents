import EFXNPlusFive.SingleFrame

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous.Single
open Finset Quartet ProtectedStop
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}

def Paid (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (T : Finset G) :=
  ∀ r, r ≠ ρ → ∀ g ∈ T, value v r (T.erase g) ≤ value v r (B r)

theorem Paid.reserve (nn : ∀ i g, 0 ≤ v i g) (paid : Paid v ρ B T) :
    Safe v (cost v ρ B T) T := by
  intro i g gt
  exact lift_cost (v_mono _ nn ρ (erase_subset g T)) (fun j jn => paid j jn g gt) i

theorem Arc.replace (e : Arc v C ρ B h d x a i t) (dc : d ∈ C)
    (xd : x ≠ d) (xh : x ≠ h) : value v t (B t) < value v t {x,h} := by
  have win := e.gain
  rw [v_two _ _ xd] at win
  rw [v_two _ _ xh]
  exact win.trans_le (add_le_add le_rfl (e.high.2 _ dc))

/-- Three useful paths where the first endpoint may lose utility.
The guard paid there is checked against its new receipt as well as
old prices. All other endpoints keep or improve their old receipts. -/
theorem three_test (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clr : Clear (Edge v ρ B)) (inr : i ≠ ρ) (knr : k ≠ ρ) (jnr : j ≠ ρ)
    (it : Walk (Edge v ρ B) i t) (kw : Walk (Edge v ρ B) k w) (jr : Walk (Edge v ρ B) j r)
    (ik : Separated (Edge v ρ B) i t k w) (ij : Separated (Edge v ρ B) i t j r)
    (kj : Separated (Edge v ρ B) k w j r)
    (hr : v ρ h ≤ value v ρ R)
    (pay : ∀ g ∈ C, v t g ≤ value v t T)
    (wp : value v w (B w) ≤ value v w P) (wq : value v r (B r) ≤ value v r Q)
    (bal : ∀ j', mark R j' + mark T j' + mark P j' + mark Q j' =
      bit h j' + mark (B i) j' + mark (B k) j' + mark (B j) j' + bit c j' + bit d j')
    (headR : Safe v (cost v ρ B R) R) (headT : Safe v (cost v ρ B R) T)
    (tR : ∀ g ∈ R, value v t (R.erase g) ≤ value v t T)
    (pp : Packet C P) (pq : Packet C Q) :
    ∃ alloc : OwnerMap I G, IsEFX v alloc := by
  have tn := walk_away it inr
  have wn := walk_away kw knr
  have rn := walk_away jr jnr
  let F := fun a => if a = t then min (cost v ρ B R a) (value v t T)
    else cost v ρ B R a
  have floor (a : I) (g : G) (gc : g ∈ C) : v a g ≤ F a := by
    by_cases ae : a = t
    · subst a; simpa [F] using And.intro (s.budget hr t _ gc) (pay _ gc)
    simpa [F,ae] using s.budget hr a _ gc
  have held (a : I) (an : a ≠ ρ) : F a ≤ value v a (B a) := by
    by_cases ae : a = t
    · simp [F,ae,cost,tn]
    simp [F,ae,cost,an]
  have keep {Y : Finset G} (heads : Safe v (cost v ρ B R) Y)
      (new : ∀ g ∈ Y, value v t (Y.erase g) ≤ value v t T) : Safe v F Y := by
    intro a g gy
    by_cases ae : a = t
    · subst a; simpa [F] using And.intro (heads t g gy) (new g gy)
    simpa [F,ae] using heads a g gy
  exact s.fill3_floor nn clr inr knr jnr tn wn rn it kw jr ik ij kj F floor held
    (show F ρ ≤ value v ρ R by simp [F,tn.symm,cost])
    (show F t ≤ value v t T by simp [F]) ((held _ wn).trans wp) ((held _ rn).trans wq)
    bal (keep headR tR) (keep headT (fun _ _ => v_mono _ nn _ (erase_subset _ _)))
    (safe_packet_floor nn s.peak.1 floor pp) (safe_packet_floor nn s.peak.1 floor pq)

namespace Frame
variable (s : Frame v C ρ B h c d p i k j u b x y f z)
include s

theorem paidT : Paid v ρ B {x,y,b} := fun r rn =>
  three_heads r s.xy s.bx.symm s.by'.symm (s.safeXY r rn) (s.safeB r rn)
    (by rw [pair_comm]; exact s.safeBY _ rn)

theorem paidU : Paid v ρ B {x,y,z} := fun r rn =>
  three_heads r s.xy s.xz s.yz (s.safeXY r rn) (s.safeZ r rn) (s.safeYZ r rn)

theorem paidN : Paid v ρ B {y,b,z} := fun r rn =>
  three_heads r s.by'.symm s.yz s.bz (by rw [pair_comm]; exact s.safeBY r rn)
    (s.safeYZ _ rn) (s.safeBZ _ rn)

theorem paidS : Paid v ρ B {x,b,z} := fun r rn =>
  three_heads r s.bx.symm s.xz s.bz (s.safeB r rn) (s.safeZ r rn) (s.safeBZ _ rn)

theorem U_reserve : value v ρ {x,y,z} < v ρ h := by
  by_contra! hr
  obtain ⟨w,fw⟩ := s.V
  obtain ⟨r,ur⟩ := s.flip.U
  have ib : value v i (B i) ≤ value v i {h,b} := by
    rw [s.Xi,v_two _ _ s.ub,v_two _ _ s.bh.symm]
    exact add_le_add (s.highI.2 _ s.uC) le_rfl
  apply s.no
  refine s.deck.fill3 s.nn s.clear s.inr s.knr s.jnr s.inr fw.away ur.away
    (show Walk (Edge v ρ B) i i from .refl) fw.path ur.path
    (Or.inr (fw.exclude s.srcI s.ik)) (Or.inr (ur.exclude s.srcI s.ij))
    (Or.inr (ur.exclude s.srcK s.kj)) hr ib fw.gain.le ur.gain.le ?_
    (s.paidU.reserve s.nn)
    (s.deck.safe_pair hr s.deck.peak.1 s.bC s.bh.symm)
    (s.deck.safe_pair hr s.fC s.deck.pc s.fc)
    (s.deck.safe_pair hr s.uC s.deck.pd s.ud)
  intro l
  rw [s.frame_stock,mark_three s.xy s.xz s.yz,mark_two s.bh.symm,mark_two s.fc,mark_two s.ud]
  omega

theorem N_reserve : value v ρ {y,b,z} < v ρ h := by
  by_contra! hr
  obtain ⟨w,fw⟩ := s.flip.V
  obtain ⟨r,ur⟩ := s.U
  obtain ⟨t,xt⟩ := s.X
  apply s.no
  refine s.deck.fill3 s.nn s.clear s.inr s.knr s.jnr xt.away fw.away ur.away
    xt.path fw.path ur.path (Or.inr (fw.exclude s.srcI s.ik))
    (Or.inr (ur.exclude s.srcI s.ij)) (Or.inr (ur.exclude s.srcK s.kj))
    hr xt.gain.le fw.gain.le (ur.replace s.deck.pc s.uc s.uh).le ?_
    (s.paidN.reserve s.nn)
    (s.deck.safe_pair hr s.xC s.deck.pc s.xc)
    (s.deck.safe_pair hr s.fC s.deck.pd s.fd)
    (s.deck.safe_pair hr s.uC s.deck.peak.1 s.uh)
  intro l
  rw [s.frame_stock,mark_three s.by'.symm s.yz s.bz,mark_two s.xc,mark_two s.fd,mark_two s.uh]
  omega

theorem trial_i (it : Walk (Edge v ρ B) i t)
    (lc : l ∈ C) (lh : l ≠ h)
    (bal : ∀ g, mark T g + bit l g = bit x g + bit y g + bit b g + bit z g)
    (paid : Paid v ρ B T) (cap : ∀ g ∈ T, value v ρ (T.erase g) ≤ v ρ h) :
    value v t T < v t h := by
  by_contra! win
  have hi := high_cone s.deck s.opt s.pr s.nn s.no s.hc s.tri s.ik s.ij s.kj s.highI
    (walk_away it s.inr) it
  obtain ⟨w,fw⟩ := s.V
  obtain ⟨r,ur⟩ := s.flip.U
  have hr := in_packet s.nn ρ (show h ∈ ({h,l} : Finset G) by simp)
  have safe : Safe v (cost v ρ B {h,l}) T := by
    intro a g gt
    exact lift_cost ((cap _ gt).trans hr) (fun j jn => paid j jn g gt) a
  have pay : ∀ g ∈ C, v t g ≤ value v t T := fun _ gc => (hi.2 _ gc).trans win
  apply s.no
  refine three_test s.deck s.nn s.clear s.inr s.knr s.jnr it fw.path ur.path
    (Or.inr (fw.exclude s.srcI s.ik)) (Or.inr (ur.exclude s.srcI s.ij))
    (Or.inr (ur.exclude s.srcK s.kj)) hr pay fw.gain.le ur.gain.le ?_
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

theorem U_cone (it : Walk (Edge v ρ B) i t) : value v t {x,y,z} < v t h := by
  refine s.trial_i it s.bC s.bh ?_ s.paidU
    (fun _ _ => (v_mono v s.nn ρ (erase_subset _ _)).trans s.U_reserve.le)
  intro g
  rw [mark_three s.xy s.xz s.yz]
  omega

theorem N_cone (it : Walk (Edge v ρ B) i t) : value v t {y,b,z} < v t h := by
  refine s.trial_i it s.xC s.xh ?_ s.paidN
    (fun _ _ => (v_mono v s.nn ρ (erase_subset _ _)).trans s.N_reserve.le)
  intro g
  rw [mark_three s.by'.symm s.yz s.bz]
  omega

end Frame
end
#print axioms three_test
#print axioms Frame.U_reserve
#print axioms Frame.N_reserve
#print axioms Frame.U_cone
#print axioms Frame.N_cone
end EFXNPlusFive.Homogeneous.Single
