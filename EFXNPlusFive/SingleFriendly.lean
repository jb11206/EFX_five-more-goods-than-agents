import EFXNPlusFive.SingleSpread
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

/-- Lower one actual endpoint to its real incoming receipt, never to
an unpriced proxy. -/
def trim (v : I → G → ℝ) (F : I → ℝ) (t : I) (Y : Finset G) (a : I) :=
  if a = t then min (F a) (value v a Y) else F a

theorem trim_le (v : I → G → ℝ) (F : I → ℝ) (t : I) (Y : Finset G) (a : I) :
    trim v F t Y a ≤ F a := by unfold trim; split; exact min_le_left _ _; exact le_rfl

theorem Buffer.trimmed (buf : Buffer v ρ h F T) (last : Face v t (value v t Y) T) :
    Buffer v ρ h (trim v F t Y) T := by
  refine ⟨buf.1,?_⟩
  intro a ad
  by_cases at' : a = t
  · subst a
    simp only [trim,ite_true]
    exact (buf.2 _ ad).inf last
  simp only [trim,at',ite_false]; exact buf.2 _ ad

theorem Covered.buffer (cv : Covered v ρ B h i T) :
    Buffer v ρ h (old v B) T := ⟨cv.2.1,fun _ ad => cv.1 _ (mem_full.mp ad)⟩

theorem Buffer.mono (buf : Buffer v ρ h F T) (le : ∀ a ∈ full ρ, F a ≤ H a) :
    Buffer v ρ h H T := ⟨buf.1,fun a ad => (buf.2 a ad).mono (le a ad)⟩

theorem lower_face (pay : ∀ a ∈ full ρ, Face v a (max (F a) (value v a Q)) T)
    (last : Face v t (value v t Y) T) :
    ∀ a ∈ full ρ, Face v a (max (trim v F t Y a) (value v a Q)) T := by
  intro a ad
  by_cases at' : a = t
  · subst a
    simp only [trim,ite_true]
    rcases le_total (F t) (value v t Y) with e|e
    · rw [min_eq_left e]; exact pay _ ad
    rw [min_eq_right e]; exact last.mono (le_max_left _ _)
  simp only [trim,at',ite_false]; exact pay _ ad


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem trim_enter (sale : Sold v (rows ρ i) F (pairBook B k j P Q))
    (kp : P = B k ∨ (Novel B ρ i P ∧ ¬Via v ρ B i P))
    (jq : Q = B j ∨ (Novel B ρ i Q ∧ ¬Via v ρ B i Q))
    (price : ∀ a, Walk (Edge v ρ B) i a → F a = old v B a)
    (path : Walk (Edge v ρ B) i t) (Y : Finset G) :
    Sold v (full ρ) (trim v F t Y) (spread B i k j Y P Q) :=
  s.enter sale kp jq (fun a ia => (price a ia).ge)
    (fun a _ => trim_le _ _ _ _ a) path (by simp [trim])
    (fun a ia _ => (trim_le _ _ _ _ a).trans_eq (price a ia))

/-- A route to Y with all endpoint bills, together with two full
market comparisons, is sufficient even when one comparison prices
j below its original receipt. -/
theorem cross_end (sale : Sold v (rows ρ i) F (pairBook B k j P Q))
    (cmp : Sold v (rows ρ i) H (pairBook B k j R Q))
    (left : Novel B ρ i P ∧ ¬Via v ρ B i P)
    (other : Novel B ρ i R ∧ ¬Via v ρ B i R)
    (right : Novel B ρ i Q ∧ ¬Via v ρ B i Q)
    (price : ∀ a, Walk (Edge v ρ B) i a → F a = old v B a)
    (cost : ∀ a, Walk (Edge v ρ B) i a → H a = old v B a)
    (sub : R ⊆ T) (stock : Stock3 B i k j c d Y T Q)
    (yF : Buffer v ρ h F Y) (tF : Buffer v ρ h F T) (qF : Buffer v ρ h F Q)
    (yH : ∀ a ∈ full ρ, Face v a (max (H a) (value v a T)) Y)
    (qH : ∀ a ∈ full ρ, Face v a (max (H a) (value v a T)) Q)
    (path : Walk (Edge v ρ B) i t)
    (tY : Face v t (value v t Y) T) (qY : Face v t (value v t Y) Q) : False := by
  have high := s.trim_enter sale (Or.inr left) (Or.inr right) price path Y
  have low := s.trim_enter cmp (Or.inr other) (Or.inr right) cost path Y
  have assigned := spread_splice (mem_full.mpr s.knr) s.ik s.kj high
    (spread_change s.ik s.kj low s.nn sub)
  refine s.complete assigned stock ?_ ?_ ?_
  · exact (yF.trimmed (Face.own s.nn _ _)).min
      ⟨yF.1,lower_face yH (Face.own s.nn _ _)⟩
  · exact (tF.trimmed tY).min
      ⟨tF.1,fun _ _ => Face.of_full s.nn (le_max_right _ _)⟩
  exact (qF.trimmed qY).min ⟨qF.1,lower_face qH qY⟩

def dual (v : I → G → ℝ) (B : I → Finset G) (f c d : G) (a : I) :=
  max (old v B a) (max (value v a {f,c}) (value v a {f,d}))

theorem dual_in (a : I) (ia : Walk (Edge v ρ B) i a) :
    dual v B f c d a = old v B a := by
  apply max_eq_left
  apply max_le
  · exact (max_le_iff.mp (s.onlyK.tame s.srcI s.ik _ ia)).2
  exact (max_le_iff.mp (s.flip.onlyK.tame s.srcI s.ik _ ia)).2

theorem dual_guard : Buffer v ρ h (dual v B f c d) {f,c,d} := by
  refine ⟨Face.three s.fc s.fd s.deck.cd s.K_cap.le s.flip.K_cap.le s.pad_cap,?_⟩
  intro a ad
  exact Face.three s.fc s.fd s.deck.cd
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    ((s.pay_pad a (mem_full.mp ad)).trans (le_max_left _ _))

theorem actual_i (via : Via v ρ B k {x,b,z})
    (offer : Bid v ρ B {u,y} ∨ Friendly v i c d u b x y f z) :
    ∃ t, Walk (Edge v ρ B) i t ∧ Face v t (value v t {u,y}) {f,c,d} ∧
         Face v t (value v t {u,y}) {x,b,z} := by
  rcases offer with bid|friend
  · obtain ⟨t,dem,it⟩ := bid.via s.clear (s.onlyB via.bid)
    have tr := mem_full.mpr dem.1
    exact ⟨t,it,(s.dual_guard.2 t tr).mono ((s.dual_in _ it).le.trans dem.2.le),
      ((s.debt_covered s.debtS).buffer.2 t tr).mono dem.2.le⟩
  exact ⟨i,.refl,Face.of_full s.nn friend.2,Face.of_full s.nn friend.1⟩

theorem SP_cross (op : Contest v ρ i k j B c d u b x y f z U)
    (shown : AtTable ρ i k j B U {x,b,z} {u,d})
    (offer : Bid v ρ B {u,y} ∨ Friendly v i c d u b x y f z) : False := by
  have via := s.via_N (shown.sold op.paid)
  obtain ⟨t,it,tY,qY⟩ := s.actual_i via offer
  have sale : Sold v (rows ρ i) (dual v B f c d) (pairBook B k j {x,b,z} {u,d}) :=
    shown.sold fun a ad => max_le (op.paid a ad)
      (max_le (s.SP_test op shown a ad) (s.SP_other op shown a ad))
  let H := fun a => if a = j then value v j {x,b,z} else old v B a
  have cmp : Sold v (rows ρ i) H (pairBook B k j {f,c} {x,b,z}) :=
    s.one_play s.viaK (by intro a _ aj; simp [H,aj]) (by simp [H])
  have cost (a : I) (ia : Walk (Edge v ρ B) i a) : H a = old v B a := by
    simp [H,(s.in_cone ia).2.2]
  have base : ∀ a ∈ full ρ, old v B a ≤ dual v B f c d a := fun _ _ => le_max_left _ _
  have yH (a : I) (ad : a ∈ full ρ) : Face v a (max (H a) (value v a {f,c,d})) {u,y} := by
    by_cases aj : a = j
    · subst a
      have le := (in_packet s.nn j (show f ∈ ({f,c,d} : Finset G) by simp)).trans
        (le_max_right (H j) _)
      exact Face.two s.uy (s.j_u.trans le) (s.j_y.trans le)
    rw [show H a = old v B a by simp [H,aj]]
    exact (s.covB.buffer.2 a ad).mono (le_max_left _ _)
  have qH (a : I) (ad : a ∈ full ρ) : Face v a (max (H a) (value v a {f,c,d})) {x,b,z} := by
    by_cases aj : a = j
    · subst a
      exact Face.of_full s.nn ((by simp [H] : value v j {x,b,z} ≤ H j).trans (le_max_left _ _))
    rw [show H a = old v B a by simp [H,aj]]
    exact ((s.debt_covered s.debtS).buffer.2 a ad).mono (le_max_left _ _)
  refine s.cross_end (flip_pair s.kd s.jd s.kj sale) cmp
    ⟨s.novelP,s.onlyP.ban s.srcI s.ij⟩ ⟨s.novelK,s.onlyK.ban s.srcI s.ik⟩
    ⟨s.novelS,s.i_no_debt s.debtS⟩ s.dual_in cost (pair_subset (by simp) (by simp))
    ?_ (s.covB.buffer.mono base) s.dual_guard ((s.debt_covered s.debtS).buffer.mono base)
    yH qH it tY qY
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.uy,
    mark_three s.fc s.fd s.deck.cd,mark_three s.bx.symm s.xz s.bz]
  omega

theorem SP_all (op : Contest v ρ i k j B c d u b x y f z U)
    (shown : AtTable ρ i k j B U {x,b,z} {u,d}) : False := by
  by_cases offer : Bid v ρ B {u,y} ∨ Friendly v i c d u b x y f z
  · exact s.SP_cross op shown offer
  exact s.SP_end op ⟨s.via_N (shown.sold op.paid),not_or.mp offer⟩ shown

end Arena
end
#print axioms Arena.SP_all
end EFXNPlusFive.Homogeneous.Single
