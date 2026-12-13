import EFXNPlusFive.SinglePrices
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

/-- A real displaced singleton, still tracked by its original slot r. -/
structure Free (C : Finset G) (ρ i : I) (B : I → Finset G) (k j r : I) (m : G) : Prop where
  rd : r ∈ rows ρ i
  rk : r ≠ k
  rj : r ≠ j
  out : m ∉ C
  eq : B r = {m}

def tariff (v : I → G → ℝ) (B : I → Finset G) (m : G) (a : I) :=
  max (old v B a) (v a m)

/-- An overloaded three-article sale. Every bill on the original market
has been checked at W, and both off-market roots cover all heads at h.
The identity of l, the last omitted arm, matters for conservation. -/
structure Load (v : I → G → ℝ) (C : Finset G) (ρ : I) (B : I → Finset G)
    (h c d : G) (i k j r : I) (m l : G) (P Q T : Finset G) : Prop where
  free : Free C ρ i B k j r m
  live : l ∈ C
  lh : l ≠ h
  balanced : ∀ g, mark P g + mark Q g + mark T g + bit l g =
    mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g
  left : Covered v ρ B h i P
  right : Covered v ρ B h i Q
  third : Covered v ρ B h i T
  sale : Sold v (rows ρ i) (tariff v B m) (extra B k j r P Q T)

theorem Free.ne (e : Free C ρ i B k j r m) (lc : l ∈ C) : m ≠ l :=
  fun eq => e.out (eq.symm ▸ lc)

theorem swap12 (sale : Sold v D F (extra B k j r P Q T))
    (kd : k ∈ D) (jd : j ∈ D) (kj : k ≠ j) (rk : r ≠ k) (rj : r ≠ j) :
    Sold v D F (extra B k j r Q P T) := by
  obtain ⟨U,shown,pay⟩ := sale.showing
  refine (Shown.sold ?_ pay)
  apply shown.exchange_slot kd jd kj
  · simp [extra,pairBook,kj,rk.symm,rj.symm]
  · simp [extra,pairBook,kj,rk.symm,rj.symm]
  · intro a ak aj; by_cases ar : a = r <;> simp [extra,pairBook,ak,aj,ar]

theorem swap23 (sale : Sold v D F (extra B k j r P Q T))
    (jd : j ∈ D) (rd : r ∈ D) (rj : r ≠ j) :
    Sold v D F (extra B k j r P T Q) := by
  obtain ⟨U,shown,pay⟩ := sale.showing
  refine (Shown.sold ?_ pay)
  apply shown.exchange_slot jd rd rj.symm
  · simp [extra,pairBook,rj.symm]
  · simp [extra,pairBook,rj.symm]
  · intro a aj ar; simp [extra,pairBook,aj,ar]

theorem perm12 (bl : Blocked v D B k j P Q T)
    (kd : k ∈ D) (jd : j ∈ D) (kj : k ≠ j) : Blocked v D B k j Q P T :=
  fun r rd rk rj sale => bl r rd rk rj (swap12 sale kd jd kj rk rj)

theorem perm23 (bl : Blocked v D B k j P Q T)
    (jd : j ∈ D) : Blocked v D B k j P T Q :=
  fun r rd rk rj sale => bl r rd rk rj (swap23 sale jd rd rj)

theorem tariff_le (v : I → G → ℝ) (B : I → Finset G) (m : G) (a : I) :
    old v B a ≤ tariff v B m a := le_max_left _ _

theorem tariff_atom (v : I → G → ℝ) (B : I → Finset G) (m : G) (a : I) :
    v a m ≤ tariff v B m a := le_max_right _ _


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem forbid (lc : l ∈ C) (lh : l ≠ h)
    (bal : ∀ g, mark P g + mark Q g + mark T g + bit l g =
      mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g)
    (cp : Covered v ρ B h i P) (cq : Covered v ρ B h i Q) (ct : Covered v ρ B h i T)
    (kill : ∀ r m, Load v C ρ B h c d i k j r m l P Q T → False) :
    Blocked v (rows ρ i) B k j P Q T := by
  intro r rd rk rj high
  obtain ⟨m,mC,eq⟩ := s.bare rd rk rj
  simp only [eq,v_one] at high
  exact kill r m ⟨⟨rd,rk,rj,mC,eq⟩,lc,lh,bal,cp,cq,ct,high⟩

theorem swap (ld : Load v C ρ B h c d i k j r m l P Q T) :
    Load v C ρ B h c d i k j r m l Q P T := by
  refine ⟨ld.free,ld.live,ld.lh,?_,ld.right,ld.left,ld.third,
    swap12 ld.sale s.kd s.jd s.kj ld.free.rk ld.free.rj⟩
  intro g; rw [add_comm (mark Q g),ld.balanced]

theorem turn (ld : Load v C ρ B h c d i k j r m l P Q T) :
    Load v C ρ B h c d i k j r m l P T Q := by
  refine ⟨ld.free,ld.live,ld.lh,?_,ld.left,ld.third,ld.right,
    swap23 ld.sale s.jd ld.free.rd ld.free.rj⟩
  intro g; have := ld.balanced g; omega

theorem tariff_cap (ld : Load v C ρ B h c d i k j r m l P Q T) :
    v ρ m ≤ v ρ h := by
  by_contra! gt
  have hr : v ρ h ≤ value v ρ {m} := by rw [v_one]; exact gt.le
  have hi := in_packet s.nn i (show h ∈ ({h,l} : Finset G) by simp)
  have weak : ∀ a ∈ rows ρ i, old v B a ≤ tariff v B m a := fun a _ => tariff_le _ _ _ a
  have one : Stage v ρ i {m} {h,l} (tariff v B m) {m} :=
    ⟨Face.one (aggregate s.nn _ _) _,Face.one (aggregate s.nn _ _) _,
      fun a _ => Face.one ((s.nn a m).trans (tariff_atom _ _ _ _)) _⟩
  refine s.reject3 ld.free.rd ld.free.rk ld.free.rj ld.sale ?_ one
    ((s.pair_covered s.highI.1 ld.live ld.lh.symm).stage hr hi weak)
    (ld.left.stage hr hi weak) (ld.right.stage hr hi weak) (ld.third.stage hr hi weak)
  intro g
  rw [ld.free.eq,mark_two ld.lh.symm]
  have := ld.balanced g
  omega

theorem buyer_k (ld : Load v C ρ B h c d i k j r m l P Q T) (nov : Novel B ρ i P) :
    Bid v ρ B P := by
  obtain ⟨U,shown,pay⟩ := (ld.sale.mono (H := old v B) (fun _ _ => tariff_le _ _ _ _)).showing
  have eq : extra B k j r P Q T k = P := by simp [extra,ld.free.rk.symm,s.kj]
  have bid := s.buyer_at shown pay s.kd (by rw [eq]; exact nov)
  rwa [eq] at bid

theorem take_spare (ld : Load v C ρ B h c d i k j r m l P Q T)
    (pays : Face v i (value v i {m,l}) P)
    (qays : Face v i (value v i {m,l}) Q)
    (tays : Face v i (value v i {m,l}) T) : False := by
  have ml := ld.free.ne ld.live
  have hr : v ρ h ≤ value v ρ {h} := by simp
  have ri : Stage v ρ i {h} {m,l} (tariff v B m) {h} :=
    ⟨Face.one (aggregate s.nn _ _) _,Face.one (aggregate s.nn _ _) _,
      fun a _ => Face.one ((s.nn a m).trans (tariff_atom _ _ _ _)) _⟩
  have yi : Stage v ρ i {h} {m,l} (tariff v B m) {m,l} :=
    ⟨Face.two ml ((s.tariff_cap ld).trans hr) ((s.deck.peak.2 _ ld.live).trans hr),
      Face.own s.nn _ _, fun a _ => Face.two ml (tariff_atom _ _ _ _)
       ((s.deck.paid a l ld.live).trans (tariff_le _ _ _ _))⟩
  have stage {Z : Finset G} (cv : Covered v ρ B h i Z)
      (face : Face v i (value v i {m,l}) Z) : Stage v ρ i {h} {m,l} (tariff v B m) Z :=
    ⟨fun _ gt => (cv.2.1 _ gt).trans hr,face,
      fun a ad _ gt => (cv.1 a (mem_rows.mp ad).1 _ gt).trans (tariff_le _ _ _ _)⟩
  refine s.reject3 ld.free.rd ld.free.rk ld.free.rj ld.sale ?_ ri yi
    (stage ld.left pays) (stage ld.right qays) (stage ld.third tays)
  intro g
  rw [ld.free.eq,mark_one,mark_two ml,mark_one]
  have := ld.balanced g
  omega


/-- Insert the omitted arm with the released singleton, keeping the
two comparison articles. No restoration path or choice of carrier
is assumed: Hall's condition supplies the real new assignment. -/
theorem absorb (ld : Load v C ρ B h c d i k j r m l P Q T)
    (low : Tables v ρ i B k j P Q) :
    Sold v (rows ρ i) (tariff v B m) (extra B k j r P Q {m,l}) := by
  have cmp := s.add_release low ld.free.rk ld.free.rj
    (show B r ⊆ ({m,l} : Finset G) by simp [ld.free.eq])
  refine ld.sale.raise cmp ld.free.rd ?_ ?_
  · intro a _ ar; simp [extra,ar]
  · intro a _ gt
    have price : old v B a < v a m := by simpa [tariff] using gt
    rw [tariff,max_eq_right price.le,extra,Function.update_self]
    exact in_packet s.nn _ (by simp)

/-- The physical conclusion once a single article has been dropped.
The possibly reduced price at j is checked separately against every
actual deletion; all other market seats pay the full tariff. -/
theorem dropped (ld : Load v C ρ B h c d i k j r m l P Q T)
    (sale : Sold v (rows ρ i) F (extra B k j r P Q {m,l}))
    (rest : ∀ a ∈ rows ρ i, a ≠ j → tariff v B m a ≤ F a)
    (jp : Face v j (F j) P) (jq : Face v j (F j) Q) (jt : Face v j (F j) T)
    (jm : Face v j (F j) {m,l})
    (ip : Face v i (value v i T) P) (iq : Face v i (value v i T) Q)
    (im : Face v i (value v i T) {m,l}) : False := by
  have ml := ld.free.ne ld.live
  have hr : v ρ h ≤ value v ρ {h} := by simp
  have nonneg (a : I) (ad : a ∈ rows ρ i) : 0 ≤ F a := by
    by_cases aj : a = j
    · rw [aj]; exact (aggregate s.nn j _).trans (jm m (by simp))
    exact (s.nn a m).trans ((tariff_atom _ _ _ _).trans (rest _ ad aj))
  have ri : Stage v ρ i {h} T F {h} :=
    ⟨Face.one (aggregate s.nn _ _) _,Face.one (aggregate s.nn _ _) _,
      fun a ad => Face.one (nonneg _ ad) _⟩
  have ym : Stage v ρ i {h} T F {m,l} := by
    refine ⟨Face.two ml ((s.tariff_cap ld).trans hr) ((s.deck.peak.2 _ ld.live).trans hr),im,?_⟩
    intro a ad
    by_cases aj : a = j
    · exact aj.symm ▸ jm
    exact (Face.two ml (tariff_atom _ _ _ _)
       ((s.deck.paid a l ld.live).trans (tariff_le _ _ _ _))).mono (rest _ ad aj)
  have stage {Z : Finset G} (cv : Covered v ρ B h i Z)
      (jf : Face v j (F j) Z) (face : Face v i (value v i T) Z) : Stage v ρ i {h} T F Z := by
    refine ⟨fun _ gt => (cv.2.1 _ gt).trans hr,face,?_⟩
    intro a ad
    by_cases aj : a = j
    · exact aj.symm ▸ jf
    exact fun _ gt => (cv.1 a (mem_rows.mp ad).1 _ gt).trans
      ((tariff_le _ _ _ _).trans (rest _ ad aj))
  refine s.reject3 ld.free.rd ld.free.rk ld.free.rj sale ?_ ri (stage ld.third jt (Face.own s.nn _ _))
    (stage ld.left jp ip) (stage ld.right jq iq) ym
  intro g
  rw [ld.free.eq,mark_one,mark_two ml,mark_one]
  have := ld.balanced g
  omega

theorem take_article (ld : Load v C ρ B h c d i k j r m l P Q T)
    (low : Tables v ρ i B k j P Q)
    (ip : Face v i (value v i T) P) (iq : Face v i (value v i T) Q)
    (im : Face v i (value v i T) {m,l}) : False := by
  have cheap {Z : Finset G} (cv : Covered v ρ B h i Z) : Face v j (tariff v B m j) Z :=
    fun _ gt => (cv.1 _ s.jnr _ gt).trans (tariff_le _ _ _ _)
  exact s.dropped ld (s.absorb ld low) (fun _ _ _ => le_rfl)
    (cheap ld.left) (cheap ld.right) (cheap ld.third)
    (Face.two (ld.free.ne ld.live) (tariff_atom _ _ _ _)
      ((s.deck.paid _ _ ld.live).trans (tariff_le _ _ _ _))) ip iq im

end Arena
end
#print axioms Arena.tariff_cap
#print axioms Arena.take_spare
#print axioms Arena.take_article
end EFXNPlusFive.Homogeneous.Single
