import EFXNPlusFive.SingleFriendly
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

/-- The three tested debts; the remaining one is globally affordable. -/
def fourPrice (v : I → G → ℝ) (B : I → Finset G) (x y b z : G) (a : I) :=
  max (old v B a) (max (value v a {x,y,b}) (max (value v a {x,y,z}) (value v a {x,b,z})))

theorem Face.four (xy : x ≠ y) (xb : x ≠ b) (xz : x ≠ z)
    (yb : y ≠ b) (yz : y ≠ z) (bz : b ≠ z)
    (t : value v i {x,y,b} ≤ α) (u : value v i {x,y,z} ≤ α)
    (s : value v i {x,b,z} ≤ α) (n : value v i {y,b,z} ≤ α) :
    Face v i α {x,y,b,z} := by
  intro g hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · simpa [xy,xb,xz] using n
  · simpa [erase_insert_of_ne xy,yb,yz] using s
  · simpa [erase_insert_of_ne xb,erase_insert_of_ne yb,bz] using u
  · simpa [erase_insert_of_ne xz,erase_insert_of_ne yz,erase_insert_of_ne bz] using t


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem four_in (a : I) (ia : Walk (Edge v ρ B) i a) :
    fourPrice v B x y b z a = old v B a :=
  max_eq_left (max_le (s.low_in s.debtT _ ia)
    (max_le (s.low_in s.debtU _ ia) (s.low_in s.debtS _ ia)))

theorem four_guard : Buffer v ρ h (fourPrice v B x y b z) {x,y,b,z} := by
  refine ⟨Face.four s.xy s.bx.symm s.xz s.by'.symm s.yz s.bz
    (s.reserve s.debtT).le s.U_reserve.le (s.reserve s.debtS).le s.N_reserve.le,?_⟩
  intro a ad
  exact Face.four s.xy s.bx.symm s.xz s.by'.symm s.yz s.bz
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((s.paidN_all _ (mem_full.mp ad)).trans (le_max_left _ _))

theorem four_stock : Stock3 B i k j c d {x,y,b,z} {f,c} {u,d} := by
  intro g
  have fresh : x ∉ ({y,b,z} : Finset G) := by simp [s.xy,s.bx.symm,s.xz]
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.fc,
    mark_two s.ud,mark_insert fresh,mark_three s.by'.symm s.yz s.bz]
  omega

theorem four_sale (op : Contest v ρ i k j B c d u b x y f z U)
    (shown : AtTable ρ i k j B U {u,d} {f,c}) :
    Sold v (rows ρ i) (fourPrice v B x y b z) (pairBook B k j {f,c} {u,d}) := by
  obtain ⟨t,u',s'⟩ := s.PK_test op shown
  exact (swap_pair shown s.kd s.jd s.kj).sold fun a ad =>
    max_le (op.paid a ad) (max_le (t a ad) (max_le (u' a ad) (s' a ad)))

theorem four_low : Tables v ρ i B k j (B k) {u,d} := by
  obtain ⟨t,dem,jt⟩ := s.viaP
  refine route_sale s.clear jt (fun _ ja _ => s.j_rows ja) (by rw [pair_at_j]; exact dem.2.le) ?_
  intro a _ aj
  by_cases ak : a = k
  · rw [ak,pair_at_k s.kj]
  exact pair_other ak aj

theorem four_prices (arc : Arc v C ρ B h c l i k t) :
    Face v t (value v t {x,y,b,z}) {u,d} ∧ v t f ≤ value v t {x,y,b,z} := by
  have lk := arc.req.1
  have lc : l ≠ c := fun eq => s.deck.free _ (eq ▸ lk)
  have belong : l ∈ ({x,y,b,z} : Finset G) := by
    rw [s.Xk] at lk
    exact pair_subset (by simp) (by simp) lk
  have le (g : G) (gc : g ≠ c) (low : value v t {g,c} ≤ old v B t) :
      v t g ≤ value v t {x,y,b,z} := by
    have won := low.trans arc.gain.le
    rw [v_two _ _ gc,v_two _ _ lc] at won
    exact (le_of_add_le_add_right won).trans (in_packet s.nn t belong)
  exact ⟨Face.two s.ud
    (le _ s.uc (max_le_iff.mp (s.flip.onlyP.tame s.srcI s.ij _ arc.path)).2)
    (le _ s.deck.cd.symm (s.flip.pay_pad _ arc.away)),
    le _ s.fc (max_le_iff.mp (s.onlyK.tame s.srcI s.ik _ arc.path)).2⟩


theorem PK_end (op : Contest v ρ i k j B c d u b x y f z U)
    (shown : AtTable ρ i k j B U {u,d} {f,c}) : False := by
  obtain ⟨l,t,_,arc⟩ := s.X
  obtain ⟨hp,hf⟩ := s.four_prices arc
  have sale := s.four_sale op shown
  have base : ∀ a ∈ full ρ, old v B a ≤ fourPrice v B x y b z a := fun _ _ => le_max_left _ _
  have hi := s.trim_enter sale (Or.inr ⟨s.novelK,s.onlyK.ban s.srcI s.ik⟩)
    (Or.inr ⟨s.novelP,s.onlyP.ban s.srcI s.ij⟩) s.four_in arc.path
  rcases le_total (v t c) (value v t {x,y,b,z}) with cap|cap
  · exact s.complete (hi {x,y,b,z}) s.four_stock
      (s.four_guard.trimmed (Face.own s.nn _ _))
      ((s.covK.buffer.mono base).trimmed (Face.two s.fc hf cap))
      ((s.covP.buffer.mono base).trimmed hp)
  have keep : value v t {x,y,b,z} ≤ value v t {f,c} :=
    cap.trans (in_packet s.nn _ (by simp))
  have hk := Face.own s.nn t ({f,c} : Finset G)
  have sub : B k ⊆ ({x,y,b,z} : Finset G) := by
    rw [s.Xk]; exact pair_subset (by simp) (by simp)
  have low := s.trim_enter s.four_low (Or.inl rfl) (Or.inr ⟨s.novelP,s.onlyP.ban s.srcI s.ij⟩)
    (fun _ _ => rfl) arc.path {f,c}
  have assigned := spread_splice (mem_full.mpr s.knr) s.ik s.kj (hi {f,c})
    (spread_change s.ik s.kj low s.nn sub)
  have stock : Stock3 B i k j c d {f,c} {x,y,b,z} {u,d} := by
    intro g; rw [add_comm (mark _ _),s.four_stock]
  have maxP : ∀ a ∈ full ρ, trim v (old v B) t {f,c} a ≤
      max (trim v (old v B) t {f,c} a) (value v a {x,y,b,z}) := fun _ _ => le_max_left _ _
  refine s.complete assigned stock ?_ ?_ ?_
  · exact ((s.covK.buffer.mono base).trimmed hk).min
      ((s.covK.buffer.trimmed hk).mono maxP)
  · exact (s.four_guard.trimmed (Face.of_full s.nn keep)).min
      ⟨s.four_guard.1,fun _ _ => Face.of_full s.nn (le_max_right _ _)⟩
  exact ((s.covP.buffer.mono base).trimmed (hp.mono keep)).min
    ((s.covP.buffer.trimmed (hp.mono keep)).mono maxP)

theorem no_kind (op : Contest v ρ i k j B c d u b x y f z U)
    (table : AtTable ρ i k j B U P Q) (kind : Kind v ρ i k j B c d u b x y f z P Q) :
    False := by
  cases kind with
  | PK => exact s.PK_end op table
  | TP => exact s.TP_end op table
  | TK => exact s.TK_end op table
  | UP => exact s.UP_end op table
  | TJ via => exact s.TJ_end op via table
  | UL => exact s.UL_end op table
  | SP => exact s.SP_all op table
  | SK => exact s.SK_end op table
  | SN ok => exact s.SN_end op ok table

/-- Guarded market terminal. Works for the single low root, the all-high
three-single selector, and the two-single/one-broad selector. -/
theorem impossible : False := by
  obtain ⟨U,op⟩ := s.contest
  obtain ⟨P,Q,shown,leg⟩ := s.standard op
  exact leg.elim (s.no_kind op shown) (s.flip.no_kind (opposite op) shown)

end Arena
end
#print axioms Arena.PK_end
#print axioms Arena.impossible
end EFXNPlusFive.Homogeneous.Single
