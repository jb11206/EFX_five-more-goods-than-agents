import EFXNPlusFive.SingleExits
import EFXNPlusFive.ExchangeMarket
import EFXNPlusFive.HighStationary

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous.Single
open Finset Quartet ProtectedStop Exchange
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}

variable {D L : Finset I} {F H : I → ℝ}
  {U V A : I → Finset G} {S Z : Finset G} {σ : Equiv.Perm I}
  {α β : ℝ}

def bill (v : I → G → ℝ) (B : I → Finset G) (R : Finset G) (a : I) :=
  max (old v B a) (value v a R)

theorem baseline (v : I → G → ℝ) (B : I → Finset G) (R : Finset G) :
    ∀ a ∈ rows ρ i, old v B a ≤ bill v B R a := fun _ _ => le_max_left _ _

theorem low_bill (pay : SeatsPay v ρ B T) (veto : Finset G) :
    ∀ a ∈ rows ρ i, value v a T ≤ bill v B veto a :=
  fun a ad => (pay a (mem_rows.mp ad).1).trans (le_max_left _ _)

theorem pay_bill (op : Contest v ρ i k j B c d u b x y f z U)
    (table : AtTable ρ i k j B U P Q) (test : Tested v ρ i U R) :
    Sold v (rows ρ i) (bill v B R) (pairBook B k j P Q) :=
  table.sold (fun a ad => max_le (op.paid a ad) (test _ ad))

theorem Only.tame (oh : Only v ρ B w R) (src : PairSource v ρ B a) (ne : a ≠ w) :
    ∀ t, Walk (Edge v ρ B) a t → bill v B R t ≤ old v B t := by
  intro t at'
  apply max_le le_rfl
  exact le_of_not_gt fun gt => oh.ban src ne ⟨t,⟨walk_away at' src.1,gt⟩,at'⟩


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem bill_swap (sale : Sold v (rows ρ i) (bill v B R) (pairBook B k j P Q))
    (low : Tables v ρ i B k j T Q) (sub : R ⊆ T) :
    Sold v (rows ρ i) (bill v B R) (pairBook B k j T Q) := by
  refine sale.raise low s.kd ?_ ?_
  · intro a _ ak; by_cases aj : a = j <;> simp [pairBook,ak,aj]
  · intro a _ gt
    have owe : old v B a < value v a R := by simpa [bill] using gt
    rw [pair_at_k s.kj,bill,max_eq_right owe.le]
    exact v_mono _ s.nn _ sub

theorem i_y : v i y ≤ v i u := by
  have ht := s.safeBY i s.inr
  rw [pair_comm,s.Xi,v_two _ _ s.by'.symm,v_two _ _ s.ub] at ht
  exact le_of_add_le_add_right ht

theorem TJ_fresh (sale : Sold v (rows ρ i) (bill v B {f,c}) (pairBook B k j {x,y,b} {u,z}))
    (via : Via v ρ B j {x,y,b})
    (tj : value v i {u,z} ≤ value v i {x,y,b})
    (tq : value v i {f,c,d} ≤ value v i {x,y,b}) : False := by
  have base : ∀ a ∈ rows ρ i, old v B a ≤ bill v B {f,c} a := baseline _ _ _
  have lic := (sale.mono base)
  have bid := (s.two_info lic s.novelT s.novelJ).2.1
  have cap : value v ρ {f,z} ≤ v ρ h :=
    (v_mono _ s.nn _ (pair_subset (by simp) (by simp))).trans (s.XjB_cap bid).le
  have paid := s.fresh_pair_j s.novelJ ((s.onlyJ via).ban s.srcJ s.kj.symm)
    (flip_pair s.kd s.jd s.kj sale) s.viaP base (s.onlyK.tame s.srcJ s.kj.symm)
  have sub : ({f,c} : Finset G) ⊆ {f,z,c} := pair_subset (by simp) (by simp)
  have high := s.bill_swap paid (s.K_insert sub) sub
  have guard : Guard v ρ i h (bill v B {f,c}) {f,z,c} :=
    Guard.triple s.fz s.fc s.zc cap s.K_cap.le s.z_cap (low_bill s.fullXj _)
      (fun _ _ => le_max_right _ _) (low_bill s.pay_z _)
  have tri : Triad v ρ i k j B h c d (bill v B {f,c}) {x,y,b} {u,d} {f,z,c} := by
    refine s.triad base ?_ (s.debt_covered s.debtT) s.covP guard
    intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,
      mark_three s.fz s.fc s.zc,mark_three s.xy s.bx.symm s.by'.symm]
    omega
  have iu := (in_packet s.nn i (show u ∈ ({u,z} : Finset G) by simp)).trans tj
  refine s.finish_three tri.turn high (Face.three s.fz s.fc s.zc ?_ ?_ ?_)
    (Face.two s.ud iu (s.flip.i_u.trans iu))
  · apply le_trans _ tj
    rw [v_two _ _ s.fz,v_two _ _ s.uz]
    exact add_le_add s.i_f le_rfl
  · exact (v_mono _ s.nn _ (pair_subset (by simp) (by simp))).trans tq
  · apply le_trans _ tj
    rw [pair_comm,v_two _ _ s.zc.symm,v_two _ _ s.uz]
    exact add_le_add s.i_u le_rfl

theorem SN_fresh (sale : Sold v (rows ρ i) (bill v B {u,d}) (pairBook B k j {x,b,z} {f,y}))
    (ok : Permit v ρ i k B c d u b x y f z)
    (sq : value v i {u,c,d} ≤ value v i {x,b,z}) : False := by
  have base : ∀ a ∈ rows ρ i, old v B a ≤ bill v B {u,d} a := baseline _ _ _
  have cap : value v ρ {u,y} ≤ v ρ h :=
    (v_mono _ s.nn _ (pair_subset (by simp) (by simp))).trans (s.XiY_cap ok.1.bid ok.2.1).le
  have paid := s.fresh_pair_k s.novelN (s.noN ok.1.bid)
    sale s.viaK base (s.onlyP.tame s.srcK s.kj)
  have sub : ({u,d} : Finset G) ⊆ {u,y,d} := pair_subset (by simp) (by simp)
  have high := s.bill_swap (flip_pair s.kd s.jd s.kj paid) (s.P_insert sub) sub
  have guard : Guard v ρ i h (bill v B {u,d}) {u,y,d} :=
    Guard.triple s.uy s.ud s.yd cap s.P_cap.le (s.flip.y_cap ok.1.bid ok.2.1)
      (low_bill (not_bid ok.2.1) _) (fun _ _ => le_max_right _ _)
      (low_bill (s.flip.pay_y ok.1.bid) _)
  have tri : Triad v ρ i k j B h c d (bill v B {u,d}) {x,b,z} {f,c} {u,y,d} := by
    refine s.triad base ?_ (s.debt_covered s.debtS) s.covK guard
    intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.fc,
      mark_three s.uy s.ud s.yd,mark_three s.bx.symm s.xz s.bz]
    omega
  have iu := (in_packet s.nn i (show u ∈ ({u,c,d} : Finset G) by simp)).trans sq
  have hd : value v i {u,d} ≤ value v i {x,b,z} :=
    (v_mono _ s.nn _ (pair_subset (by simp) (by simp))).trans sq
  refine s.finish_three tri.turn high (Face.three s.uy s.ud s.yd ?_ hd ?_) (s.i_K.mono iu)
  · by_contra! gt
    apply ok.2.2
    refine ⟨gt.le,le_trans ?_ (sq.trans gt.le)⟩
    rw [v_tri _ _ s.fc s.fd s.deck.cd,v_tri _ _ s.uc s.ud s.deck.cd]
    exact add_le_add (add_le_add s.i_f le_rfl) le_rfl
  · apply le_trans _ hd
    rw [v_two _ _ s.yd,v_two _ _ s.ud]
    exact add_le_add s.i_y le_rfl

variable (op : Contest v ρ i k j B c d u b x y f z U)
include op

theorem TJ_end (via : Via v ρ B j {x,y,b}) (shown : AtTable ρ i k j B U {x,y,b} {u,z}) :
    False := by
  have guard : Guard v ρ i h (old v U) {f,c,d} :=
    Guard.triple s.fc s.fd s.deck.cd s.K_cap.le s.flip.K_cap.le s.pad_cap
      (s.TJ_test op via shown) (s.flip.TJ_test (opposite op) via shown) (basic op s.pay_pad)
  by_cases it' : value v i {x,y,b} ≤ max (value v i {u,z}) (value v i {f,c,d})
  · have cmp := s.pair_play s.viaK via (Or.inl (s.onlyK.ban s.srcJ s.kj.symm))
    have low := s.switched cmp
      (show ({f,c} : Finset G) ⊆ {f,c,d} from pair_subset (by simp) (by simp))
    refine s.two_choices (s.triad (up_price op) ?_ s.covJ (s.debt_covered s.debtT) guard)
      (flip_pair s.kd s.jd s.kj (shown_high shown v)) low s.covJ.1 s.paidT (Face.of_full s.nn it')
    intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.uz,
      mark_three s.fc s.fd s.deck.cd,mark_three s.xy s.bx.symm s.by'.symm]
    omega
  obtain ⟨tj,tq⟩ := max_le_iff.mp (lt_of_not_ge it').le
  exact s.TJ_fresh (pay_bill op shown (s.TJ_test op via shown)) via tj tq

theorem SN_end (ok : Permit v ρ i k B c d u b x y f z)
    (shown : AtTable ρ i k j B U {x,b,z} {f,y}) : False := by
  have guard : Guard v ρ i h (old v U) {u,c,d} :=
    Guard.triple s.uc s.ud s.deck.cd s.flip.P_cap.le s.P_cap.le s.pad_cap
      (s.flip.SN_test (opposite op) ok.flip shown) (s.SN_test op ok shown) (basic op s.pay_pad)
  by_cases it' : value v i {x,b,z} ≤ max (value v i {f,y}) (value v i {u,c,d})
  · have cmp := s.pair_play ok.1 s.viaP (Or.inr (s.onlyP.ban s.srcK s.kj))
    have low := s.switched (flip_pair s.kd s.jd s.kj cmp)
      (show ({u,d} : Finset G) ⊆ {u,c,d} from pair_subset (by simp) (by simp))
    refine s.two_choices (s.triad (up_price op) ?_ s.covN (s.debt_covered s.debtS) guard)
      (flip_pair s.kd s.jd s.kj (shown_high shown v)) low s.covN.1 s.paidS (Face.of_full s.nn it')
    intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.yf.symm,
      mark_three s.uc s.ud s.deck.cd,mark_three s.bx.symm s.xz s.bz]
    omega
  exact s.SN_fresh (pay_bill op shown (s.SN_test op ok shown)) ok
    (max_le_iff.mp (lt_of_not_ge it').le).2

end Arena
end
#print axioms Arena.TJ_end
#print axioms Arena.SN_end
end EFXNPlusFive.Homogeneous.Single
