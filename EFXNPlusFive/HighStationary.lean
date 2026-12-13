import EFXNPlusFive.ProtectedGood
import EFXNPlusFive.ProtectedFloor

/-! Three genuine moved paths and one additional, stationary paired
source. Its real old pair is replaced, so its previous atoms can fund a
path, without postulating a fourth path or counting a label twice. -/
namespace EFXNPlusFive.Homogeneous
open Finset Quartet ProtectedStop

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ : I} {B : I → Finset G} {h c d : G}

theorem Deck.fill3_stationary_floor (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clear : Clear (Edge v ρ B))
    {a b r j t u w : I}
    (an : a ≠ ρ) (bn : b ≠ ρ) (rn : r ≠ ρ) (jn : j ≠ ρ)
    (ab : a ≠ b) (ar : a ≠ r) (br : b ≠ r)
    (aj : a ≠ j) (bj : b ≠ j) (rj : r ≠ j)
    (tn : t ≠ ρ) (un : u ≠ ρ) (wn : w ≠ ρ) (src : Source v ρ B j)
    (at' : Walk (Edge v ρ B) a t) (bu : Walk (Edge v ρ B) b u)
    (rw' : Walk (Edge v ρ B) r w)
    (sab : Separated (Edge v ρ B) a t b u)
    (sar : Separated (Edge v ρ B) a t r w)
    (sbr : Separated (Edge v ρ B) b u r w)
    {R P Q Y Z : Finset G} (F : I → ℝ)
    (floor : ∀ i g, g ∈ C → v i g ≤ F i)
    (hold : ∀ i, i ≠ ρ → i ≠ j → F i ≤ value v i (B i))
    (hr : F ρ ≤ value v ρ R)
    (wp : F t ≤ value v t P) (wq : F u ≤ value v u Q)
    (wy : F w ≤ value v w Y) (wz : F j ≤ value v j Z)
    (balance : ∀ x, mark R x + mark P x + mark Q x + mark Y x + mark Z x =
      bit h x + mark (B a) x + mark (B b) x + mark (B r) x + mark (B j) x
        + bit c x + bit d x)
    (headR : Safe v F R) (headP : Safe v F P)
    (headQ : Safe v F Q) (headY : Safe v F Y)
    (headZ : Safe v F Z) : ∃ A : OwnerMap I G, IsEFX v A := by
  obtain ⟨σ,pt,pu,pw,step⟩ := join3 clear at' bu rw' sab sar sbr
  have fixρ := (step ρ tn.symm un.symm wn.symm).resolve_right (fun e => e.1 rfl)
  have tj : t ≠ j := fun eq => aj (source_only src (eq ▸ at'))
  have uj : u ≠ j := fun eq => bj (source_only src (eq ▸ bu))
  have wj : w ≠ j := fun eq => rj (source_only src (eq ▸ rw'))
  have fj : σ j = j := by
    let i := σ.symm j
    have ei : σ i = j := σ.apply_symm_apply j
    have it : i ≠ t := fun he => aj (pt.symm.trans (he ▸ ei))
    have iu : i ≠ u := fun he => bj (pu.symm.trans (he ▸ ei))
    have iw : i ≠ w := fun he => rj (pw.symm.trans (he ▸ ei))
    rcases step i it iu iw with h | h
    · have h' : j = i := ei.symm.trans h
      simpa only [← h'] using ei
    · exact (src i (ei ▸ h)).elim
  let T0 := Function.update B ρ R
  let T1 := Function.update T0 a P
  let T2 := Function.update T1 b Q
  let T3 := Function.update T2 r Y
  let T := Function.update T3 j Z
  have tρ : T ρ = R := by simp [T,T3,T2,T1,T0,jn.symm,rn.symm,bn.symm,an.symm]
  have ta : T a = P := by simp [T,T3,T2,T1,aj,ar,ab]
  have tb : T b = Q := by simp [T,T3,T2,bj,br]
  have tr : T r = Y := by simp [T,T3,rj]
  have tj' : T j = Z := by simp [T]
  have old (i : I) (hρ : i ≠ ρ) (ha : i ≠ a) (hb : i ≠ b) (hr : i ≠ r) (hj : i ≠ j) :
      T i = B i := by simp [T,T3,T2,T1,T0,hρ,ha,hb,hr,hj]
  apply floor_enact T σ F
  · intro x
    have c0 := count_up B ρ R x
    have c1 := count_up T0 a P x
    have c2 := count_up T1 b Q x
    have c3 := count_up T2 r Y x
    have c4 := count_up T3 j Z x
    change count T0 x + _ = _ at c0
    change count T1 x + _ = _ at c1
    change count T2 x + _ = _ at c2
    change count T3 x + _ = _ at c3
    change count T x + _ = _ at c4
    rw [s.fix,mark_one] at c0
    rw [show T0 a = B a by simp [T0,an]] at c1
    rw [show T1 b = B b by simp [T1,T0,ab.symm,bn]] at c2
    rw [show T2 r = B r by simp [T2,T1,T0,br.symm,ar.symm,rn]] at c3
    rw [show T3 j = B j by simp [T3,T2,T1,T0,rj.symm,bj.symm,aj.symm,jn]] at c4
    have hs := s.stock x
    have hb := balance x
    omega
  · intro i
    by_cases hi : i = ρ
    · subst i; simpa [fixρ,tρ] using hr
    by_cases h1 : i = t
    · subst i; simpa [pt,ta] using wp
    by_cases h2 : i = u
    · subst i; simpa [pu,tb] using wq
    by_cases h3 : i = w
    · subst i; simpa [pw,tr] using wy
    by_cases h4 : i = j
    · subst i; simpa [fj,tj'] using wz
    have ha : σ i ≠ a := fun he => h1 (σ.injective (he.trans pt.symm))
    have hb : σ i ≠ b := fun he => h2 (σ.injective (he.trans pu.symm))
    have hr : σ i ≠ r := fun he => h3 (σ.injective (he.trans pw.symm))
    have hj : σ i ≠ j := fun he => h4 (σ.injective (he.trans fj.symm))
    have hρ : σ i ≠ ρ := fun he => hi (σ.injective (he.trans fixρ.symm))
    rw [old _ hρ ha hb hr hj]
    exact (hold _ hi h4).trans (noLoss (step i h1 h2 h3))
  · intro i
    by_cases hρ : i = ρ
    · subst i; rw [tρ]; exact headR
    by_cases ha : i = a
    · subst i; rw [ta]; exact headP
    by_cases hb : i = b
    · subst i; rw [tb]; exact headQ
    by_cases hir : i = r
    · subst i; rw [tr]; exact headY
    by_cases hj : i = j
    · subst i; rw [tj']; exact headZ
    rw [old i hρ ha hb hir hj]
    exact safe_packet_floor nn s.peak.1 floor (s.form i hρ)

end EFXNPlusFive.Homogeneous
