import EFXNPlusFive.SingleFresh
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

theorem best4 (α β γ δ : ℝ) :
    (β ≤ α ∧ γ ≤ α ∧ δ ≤ α) ∨ (α ≤ β ∧ γ ≤ β ∧ δ ≤ β) ∨
    (α ≤ γ ∧ β ≤ γ ∧ δ ≤ γ) ∨ (α ≤ δ ∧ β ≤ δ ∧ γ ≤ δ) := by
  rcases best3 (max α β) γ δ with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩
  · rcases le_total α β with e|e
    · rw [max_eq_right e] at h g
      exact Or.inr <| Or.inl ⟨e,h,g⟩
    rw [max_eq_left e] at h g
    exact Or.inl ⟨e,h,g⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨(max_le_iff.mp h).1,(max_le_iff.mp h).2,g⟩
  exact Or.inr <| Or.inr <| Or.inr ⟨(max_le_iff.mp h).1,(max_le_iff.mp h).2,g⟩


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem after_fresh (fr : Free C ρ i B k j r m) (cap : v ρ m ≤ v ρ h)
    (dt : Debt v C ρ B h x y b z l T)
    (sale : Sold v (rows ρ i) (tariff v B m) (extra B k j r {f,c} {u,d} Q))
    (iu : v i u ≤ value v i T) (im : v i m ≤ value v i T) (il : v i l ≤ value v i T) :
    False := by
  have low := s.add_release s.both fr.rk fr.rj
    (show B r ⊆ ({m,l} : Finset G) by simp [fr.eq])
  have high : Sold v (rows ρ i) (tariff v B m) (extra B k j r {f,c} {u,d} {m,l}) := by
    refine sale.raise low fr.rd ?_ ?_
    · intro a _ ar; simp [extra,ar]
    · intro a _ gt
      have price : old v B a < v a m := by simpa [tariff] using gt
      rw [tariff,max_eq_right price.le,extra,Function.update_self]
      exact in_packet s.nn _ (by simp)
  have hr : v ρ h ≤ value v ρ {h} := by simp
  have one : Stage v ρ i {h} T (tariff v B m) {h} :=
    ⟨Face.one (aggregate s.nn _ _) _,Face.one (aggregate s.nn _ _) _,
      fun a _ => Face.one ((s.nn a m).trans (tariff_atom _ _ _ _)) _⟩
  have stage {Z : Finset G} (cv : Covered v ρ B h i Z)
      (face : Face v i (value v i T) Z) : Stage v ρ i {h} T (tariff v B m) Z :=
    ⟨fun _ gt => (cv.2.1 _ gt).trans hr,face,
      fun a ad _ gt => (cv.1 a (mem_rows.mp ad).1 _ gt).trans (tariff_le _ _ _ _)⟩
  have ml := fr.ne dt.active
  have cm : Stage v ρ i {h} T (tariff v B m) {m,l} :=
    ⟨Face.two ml (cap.trans hr) ((s.deck.peak.2 _ dt.active).trans hr),
      Face.two ml im il,fun a _ => Face.two ml (tariff_atom _ _ _ _)
       ((s.deck.paid a l dt.active).trans (tariff_le _ _ _ _))⟩
  refine s.reject3 fr.rd fr.rk fr.rj high ?_ one (stage (s.debt_covered dt) (Face.own s.nn _ _))
    (stage (s.pair_covered s.fC s.deck.pc s.fc) (s.i_K.mono iu))
    (stage (s.pair_covered s.uC s.deck.pd s.ud) (Face.two s.ud iu (s.flip.i_u.trans iu))) cm
  intro g
  rw [s.frame_stock,fr.eq,mark_one,mark_two s.fc,mark_two s.ud,mark_two ml,mark_one]
  have := dt.stock g
  omega

theorem TJK (via : Via v ρ B j {x,y,b}) :
    Blocked v (rows ρ i) B k j {x,y,b} {u,z} {f,c} := by
  refine s.forbid s.deck.pd s.deck.flip.ch ?_ (s.debt_covered s.debtT)
    (s.pair_covered s.uC s.zC s.uz) (s.pair_covered s.fC s.deck.pc s.fc) ?_
  · intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.uz,
      mark_two s.fc,mark_three s.xy s.bx.symm s.by'.symm]
    omega
  intro r m ld
  rcases best4 (value v i {x,y,b}) (value v i {u,z}) (value v i {f,c}) (value v i {m,d}) with
    ⟨cross,_,spare⟩|⟨debt,mix,spare⟩|⟨debt,cross,spare⟩|⟨debt,cross,mix⟩
  · have fresh := s.fresh_j ld.free s.novelJ s.noJ (s.swap (s.turn ld)).sale
    exact s.after_fresh ld.free (s.tariff_cap ld) s.debtT fresh
      ((in_packet s.nn _ (by simp)).trans cross) ((in_packet s.nn _ (by simp)).trans spare)
      ((in_packet s.nn _ (by simp)).trans cross)
  · have play := s.pair_play s.viaK via (Or.inl (s.onlyK.ban s.srcJ s.kj.symm))
    exact s.take_article (s.swap (s.turn ld)) play
      (Face.of_full s.nn mix) (Face.of_full s.nn debt) (Face.of_full s.nn spare)
  · have kj' := (s.buyer_k (s.swap ld) s.novelJ).via s.clear (s.onlyJ via)
    have play := s.pair_play kj' via (Or.inl s.noJ)
    exact s.take_article (s.swap ld) play
      (Face.of_full s.nn cross) (Face.of_full s.nn debt) (Face.of_full s.nn spare)
  exact s.take_spare ld (Face.of_full s.nn debt) (Face.of_full s.nn cross) (Face.of_full s.nn mix)

theorem SNP (via : Via v ρ B k {x,b,z}) :
    Blocked v (rows ρ i) B k j {x,b,z} {f,y} {u,d} := by
  refine s.forbid s.deck.pc s.deck.ch ?_ (s.debt_covered s.debtS)
    (s.pair_covered s.fC s.yC s.yf.symm) (s.pair_covered s.uC s.deck.pd s.ud) ?_
  · intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.yf.symm,
      mark_two s.ud,mark_three s.bx.symm s.xz s.bz]
    omega
  intro r m ld
  rcases best4 (value v i {x,b,z}) (value v i {f,y}) (value v i {u,d}) (value v i {m,c}) with
    ⟨cross,mix,spare⟩|⟨debt,mix,spare⟩|⟨debt,cross,spare⟩|⟨debt,cross,mix⟩
  · have fresh := s.fresh_k ld.free s.novelN (s.noN via.bid) (s.turn ld).sale
    exact s.after_fresh ld.free (s.tariff_cap ld) s.debtS fresh
      ((in_packet s.nn _ (by simp)).trans mix) ((in_packet s.nn _ (by simp)).trans spare)
      ((in_packet s.nn _ (by simp)).trans cross)
  · have play := s.pair_play via s.viaP (Or.inr (s.onlyP.ban s.srcK s.kj))
    exact s.take_article (s.turn ld) play
      (Face.of_full s.nn debt) (Face.of_full s.nn mix) (Face.of_full s.nn spare)
  · have jn := (s.buyer_k (s.swap ld) s.novelN).via s.clear (s.onlyN via)
    have play := s.pair_play via jn (Or.inr (s.noN via.bid))
    exact s.take_article ld play
      (Face.of_full s.nn debt) (Face.of_full s.nn cross) (Face.of_full s.nn spare)
  exact s.take_spare ld (Face.of_full s.nn debt) (Face.of_full s.nn cross) (Face.of_full s.nn mix)

end Arena
end
#print axioms Arena.TJK
#print axioms Arena.SNP
end EFXNPlusFive.Homogeneous.Single
