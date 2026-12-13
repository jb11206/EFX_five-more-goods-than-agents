import EFXNPlusFive.SingleRelease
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

theorem Face.inf (p : Face v i α T) (q : Face v i β T) :
    Face v i (min α β) T := fun _ gt => le_min (p _ gt) (q _ gt)

theorem best3 (α β γ : ℝ) :
    (β ≤ α ∧ γ ≤ α) ∨ (α ≤ β ∧ γ ≤ β) ∨ (α ≤ γ ∧ β ≤ γ) := by
  rcases le_total α β with h|h
  · rcases le_total γ β with e|e
    · exact Or.inr <| Or.inl ⟨h,e⟩
    exact Or.inr <| Or.inr ⟨h.trans e,e⟩
  rcases le_total γ α with e|e
  · exact Or.inl ⟨h,e⟩
  exact Or.inr <| Or.inr ⟨e,h.trans e⟩


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem viaK : Via v ρ B k {f,c} := by
  obtain ⟨t,kt⟩ := s.V
  exact ⟨t,⟨kt.away,kt.gain⟩,kt.path⟩

theorem viaP : Via v ρ B j {u,d} := by
  obtain ⟨t,jt⟩ := s.flip.U
  exact ⟨t,⟨jt.away,jt.gain⟩,jt.path⟩

theorem i_K : Face v i (v i u) {f,c} := Face.two s.fc s.i_f s.i_u
theorem j_P : Face v j (v j f) {u,d} := Face.two s.ud s.j_u s.flip.j_f

/-- Whoever has access to both remaining articles can support either
choice of the stationary root. The reference price at j is only a
comparison, and the conditional conclusion retains the full tariff at
every other seat. -/
theorem both_k (a : Via v ρ B k P) (b : Via v ρ B k Q) :
    Sold v (rows ρ i) (fun t => if t = j then max (value v j P) (value v j Q)
      else old v B t) (pairBook B k j P Q) := by
  rcases le_total (value v j P) (value v j Q) with e|e
  · exact s.one_play a (by intro t _ tj; simp [tj]) (by simp [e])
  exact flip_pair s.kd s.jd s.kj
    (s.one_play b (by intro t _ tj; simp [tj]) (by simp [e]))

theorem take_both_k (ld : Load v C ρ B h c d i k j r m l P Q T)
    (a : Via v ρ B k P) (b : Via v ρ B k Q)
    (ip : Face v i (value v i T) P) (iq : Face v i (value v i T) Q)
    (im : Face v i (value v i T) {m,l})
    (jt : Face v j (max (value v j P) (value v j Q)) T) : False := by
  let W := max (value v j P) (value v j Q)
  let M := max W (value v j {m,l})
  let F : I → ℝ := fun a => if a = j then min (tariff v B m j) M else tariff v B m a
  let H : I → ℝ := fun a => if a = j then W else old v B a
  have le : ∀ a ∈ rows ρ i, F a ≤ tariff v B m a := by
    intro t _
    by_cases tj : t = j
    · simp [F,tj]
    simp [F,tj]
  have low : Sold v (rows ρ i) H (extra B k j r P Q {m,l}) :=
    s.add_release (s.both_k a b) ld.free.rk ld.free.rj (by simp [ld.free.eq])
  have high : Sold v (rows ρ i) F (extra B k j r P Q {m,l}) := by
    refine (ld.sale.mono le).raise low ld.free.rd ?_ ?_
    · intro t _ tr; simp [extra,tr]
    intro t _ gt
    rw [extra,Function.update_self]
    by_cases tj : t = j
    · subst t
      have hm : W < value v j {m,l} := by
        have wt : W < M := by simpa [F,H] using (lt_of_lt_of_le gt
          (show F j ≤ M by simp [F]))
        simpa [M] using wt
      simp [F,M,max_eq_right hm.le]
    have hm : old v B t < v t m := by simpa [F,H,tj,tariff] using gt
    rw [show F t = v t m by simp [F,tj,tariff,max_eq_right hm.le]]
    exact in_packet s.nn _ (by simp)
  have hface {Z : Finset G} (cv : Covered v ρ B h i Z)
      (jz : Face v j W Z) : Face v j (F j) Z := by
    simp only [F,ite_true]
    exact (show Face v j (tariff v B m j) Z from
      fun _ gt => (cv.1 _ s.jnr _ gt).trans (tariff_le _ _ _ _)).inf
      (jz.mono (le_max_left _ _))
  have jm : Face v j (F j) {m,l} := by
    simp only [F,ite_true]
    exact (Face.two (ld.free.ne ld.live) (tariff_atom _ _ _ _)
      ((s.deck.paid _ _ ld.live).trans (tariff_le _ _ _ _))).inf
      (Face.of_full s.nn (le_max_right _ _))
  exact s.dropped ld high (by intro t _ tj; simp [F,tj])
    (hface ld.left (Face.of_full s.nn (le_max_left _ _)))
    (hface ld.right (Face.of_full s.nn (le_max_right _ _)))
    (hface ld.third jt) jm ip iq im

theorem RPK (dt : Debt v C ρ B h x y b z l T) (nov : Novel B ρ i T) :
    Blocked v (rows ρ i) B k j T {u,d} {f,c} := by
  refine s.forbid dt.active dt.away ?_ (s.debt_covered dt)
    (s.pair_covered s.uC s.deck.pd s.ud) (s.pair_covered s.fC s.deck.pc s.fc) ?_
  · intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,mark_two s.fc]
    have := dt.stock g
    omega
  intro r m ld
  have uf := in_packet s.nn i (show u ∈ ({u,d} : Finset G) by simp)
  rcases best3 (value v i T) (value v i {u,d}) (value v i {m,l}) with
    ⟨pays,spare⟩|⟨debt,spare⟩|⟨debt,pays⟩
  · exact s.take_article (s.swap (s.turn (s.swap ld))) s.both
      (s.i_K.mono (uf.trans pays)) (Face.of_full s.nn pays) (Face.of_full s.nn spare)
  · by_cases jr : Via v ρ B j T
    · have low := s.pair_play s.viaK jr (Or.inl (s.onlyK.ban s.srcJ s.kj.symm))
      exact s.take_article (s.swap (s.turn ld)) low (s.i_K.mono uf)
        (Face.of_full s.nn debt) (Face.of_full s.nn spare)
    obtain ⟨t,dem⟩ := s.buyer_k ld nov
    have kr : Via v ρ B k T :=
      ⟨t,dem,(s.debt_paths dt dem).resolve_right (fun jt => jr ⟨t,dem,jt⟩)⟩
    exact s.take_both_k (s.turn ld) kr s.viaK (Face.of_full s.nn debt) (s.i_K.mono uf)
      (Face.of_full s.nn spare) (s.j_P.mono
       ((in_packet s.nn j (show f ∈ ({f,c} : Finset G) by simp)).trans (le_max_right _ _)))
  · exact s.take_spare ld (Face.of_full s.nn debt) (Face.of_full s.nn pays)
      (s.i_K.mono (uf.trans pays))


theorem TPK : Blocked v (rows ρ i) B k j {x,y,b} {u,d} {f,c} := s.RPK s.debtT s.novelT
theorem UPK : Blocked v (rows ρ i) B k j {x,y,z} {u,d} {f,c} := s.RPK s.debtU s.novelU
theorem SPK : Blocked v (rows ρ i) B k j {x,b,z} {u,d} {f,c} := s.RPK s.debtS s.novelS

theorem ULP : Blocked v (rows ρ i) B k j {x,y,z} {f,b} {u,d} := by
  refine s.forbid s.deck.pc s.deck.ch ?_ (s.debt_covered s.debtU)
    (s.pair_covered s.fC s.bC s.bf.symm) (s.pair_covered s.uC s.deck.pd s.ud) ?_
  · intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,
      mark_two s.bf.symm,mark_three s.xy s.xz s.yz]
    omega
  intro r m ld
  have uf := in_packet s.nn i (show u ∈ ({u,d} : Finset G) by simp)
  have un := s.onlyU.ban s.srcJ s.kj.symm
  rcases best3 (value v i {f,b}) (value v i {u,d}) (value v i {m,c}) with
    ⟨pays,spare⟩|⟨cross,spare⟩|⟨cross,pays⟩
  · exact s.take_article (s.turn ld) (s.pair_play s.U_via s.viaP (Or.inl un))
      (s.i_U.mono (uf.trans pays)) (Face.of_full s.nn pays) (Face.of_full s.nn spare)
  · have via := (s.buyer_k (s.swap ld) s.novelL).via s.clear s.onlyL
    exact s.take_article ld (s.pair_play s.U_via via (Or.inl un))
      (s.i_U.mono uf) (Face.of_full s.nn cross) (Face.of_full s.nn spare)
  · exact s.take_spare ld (s.i_U.mono (uf.trans pays))
      (Face.of_full s.nn cross) (Face.of_full s.nn pays)

end Arena
end
#print axioms Arena.TPK
#print axioms Arena.UPK
#print axioms Arena.SPK
#print axioms Arena.ULP
end EFXNPlusFive.Homogeneous.Single
