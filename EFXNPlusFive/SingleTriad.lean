import EFXNPlusFive.SingleColour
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

def Faces (v : I → G → ℝ) (D : Finset I) (F : I → ℝ) (T : Finset G) :=
  ∀ a ∈ D, Face v a (F a) T

def Guard (v : I → G → ℝ) (ρ i : I) (h : G) (F : I → ℝ) (T : Finset G) :=
  Face v ρ (v ρ h) T ∧ Faces v (rows ρ i) F T

def Stock3 (B : I → Finset G) (i k j : I) (c d : G) (P Q T : Finset G) :=
  ∀ g, mark P g + mark Q g + mark T g =
    mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g

/-- The three physical packets have paid all deletion bills except for
the row i, which has yet to make its choice. -/
structure Triad (v : I → G → ℝ) (ρ i k j : I) (B : I → Finset G)
    (h c d : G) (F : I → ℝ) (P Q T : Finset G) : Prop where
  stock : Stock3 B i k j c d P Q T
  one : Guard v ρ i h F P
  two : Guard v ρ i h F Q
  three : Guard v ρ i h F T
  pos : ∀ a ∈ rows ρ i, 0 ≤ F a

theorem Triad.swap (tri : Triad v ρ i k j B h c d F P Q T) :
    Triad v ρ i k j B h c d F Q P T := by
  refine ⟨?_,tri.two,tri.one,tri.three,tri.pos⟩
  intro g; rw [add_comm (mark Q g),tri.stock]

theorem Triad.turn (tri : Triad v ρ i k j B h c d F P Q T) :
    Triad v ρ i k j B h c d F T Q P := by
  refine ⟨?_,tri.three,tri.two,tri.one,tri.pos⟩
  intro g; have := tri.stock g; omega

theorem Guard.stage (hF : Guard v ρ i h F P) (fi : Face v i (value v i Y) P) :
    Stage v ρ i {h} Y F P :=
  ⟨by rw [v_one]; exact hF.1,fi,hF.2⟩

theorem Guard.mono (hF : Guard v ρ i h F P) (le : ∀ a ∈ rows ρ i, F a ≤ H a) :
    Guard v ρ i h H P :=
  ⟨hF.1,fun _ ad => (hF.2 _ ad).mono (le _ ad)⟩

theorem Covered.guard (cv : Covered v ρ B h i P) :
    Guard v ρ i h (old v B) P := ⟨cv.2.1,fun _ ad => cv.1 _ (mem_rows.mp ad).1⟩

theorem Guard.triple (lm : l ≠ m) (lq : l ≠ q) (mq : m ≠ q)
    (a : value v ρ {l,m} ≤ v ρ h) (b : value v ρ {l,q} ≤ v ρ h)
    (c : value v ρ {m,q} ≤ v ρ h)
    (d : ∀ t ∈ rows ρ i, value v t {l,m} ≤ F t)
    (e : ∀ t ∈ rows ρ i, value v t {l,q} ≤ F t)
    (f : ∀ t ∈ rows ρ i, value v t {m,q} ≤ F t) :
    Guard v ρ i h F {l,m,q} :=
  ⟨Face.three lm lq mq a b c,fun t td => Face.three lm lq mq (d t td) (e t td) (f t td)⟩

/-- Hall interpolation for a single replaced article. The target price
is bounded by the actual old price and by the larger of the comparison
price and the incoming article. -/
def splicePrice (v : I → G → ℝ) (F H : I → ℝ) (T : Finset G) (a : I) :=
  min (F a) (max (H a) (value v a T))

theorem splice_price (sale : Sold v D F A) (low : Sold v D H V)
    (kd : k ∈ D) (rest : ∀ a ∈ D, a ≠ k → V a = A a) (article : V k = T) :
    Sold v D (splicePrice v F H T) V := by
  refine (sale.mono (H := splicePrice v F H T) (fun _ _ => min_le_left _ _)).raise
    low kd rest ?_
  intro a _ gt
  have ht : H a < value v a T := by
    have : H a < max (H a) (value v a T) := gt.trans_le (min_le_right _ _)
    simpa using this
  rw [article,splicePrice,max_eq_right ht.le]
  exact min_le_right _ _

theorem Triad.splice (tri : Triad v ρ i k j B h c d F P Q T)
    (nn : ∀ i g, 0 ≤ v i g)
    (hp : ∀ a ∈ rows ρ i, Face v a (max (H a) (value v a T)) P)
    (hq : ∀ a ∈ rows ρ i, Face v a (max (H a) (value v a T)) Q) :
    Triad v ρ i k j B h c d (splicePrice v F H T) P Q T := by
  refine ⟨tri.stock,⟨tri.one.1,fun _ ad => (tri.one.2 _ ad).inf (hp _ ad)⟩,
    ⟨tri.two.1,fun _ ad => (tri.two.2 _ ad).inf (hq _ ad)⟩,
    ⟨tri.three.1,fun _ ad => (tri.three.2 _ ad).inf (Face.of_full nn (le_max_right _ _))⟩,
    fun a ad => le_min (tri.pos a ad) ((aggregate nn a T).trans (le_max_right _ _))⟩


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem finish_three (tri : Triad v ρ i k j B h c d F P Q T)
    (sale : Sold v (rows ρ i) F (pairBook B k j P Q))
    (ip : Face v i (value v i T) P) (iq : Face v i (value v i T) Q) : False := by
  have hr : Stage v ρ i {h} T F {h} :=
    ⟨Face.one (aggregate s.nn _ _) _,Face.one (aggregate s.nn _ _) _,
      fun a ad => Face.one (tri.pos a ad) _⟩
  refine s.reject2 sale ?_ hr (tri.three.stage (Face.own s.nn _ _))
    (tri.one.stage ip) (tri.two.stage iq)
  intro g
  rw [mark_one]
  have := tri.stock g
  omega

theorem swap_three (tri : Triad v ρ i k j B h c d F P Q T)
    (sale : Sold v (rows ρ i) F (pairBook B k j P Q))
    (low : Sold v (rows ρ i) H (pairBook B k j T Q))
    (hp : ∀ a ∈ rows ρ i, Face v a (max (H a) (value v a T)) P)
    (hq : ∀ a ∈ rows ρ i, Face v a (max (H a) (value v a T)) Q)
    (it' : Face v i (value v i P) T) (iq : Face v i (value v i P) Q) : False := by
  have high := splice_price sale low s.kd (by
    intro a _ ak; by_cases aj : a = j <;> simp [pairBook,ak,aj]) (pair_at_k s.kj)
  exact s.finish_three (tri.splice s.nn hp hq).turn high it' iq

theorem ordinary_swap (tri : Triad v ρ i k j B h c d F P Q T)
    (sale : Sold v (rows ρ i) F (pairBook B k j P Q))
    (low : Tables v ρ i B k j T Q) (cp : Paid v ρ B P) (cq : Paid v ρ B Q)
    (it' : Face v i (value v i P) T) (iq : Face v i (value v i P) Q) : False :=
  s.swap_three tri sale low
    (fun a ad => (show Face v a (old v B a) P from cp a (mem_rows.mp ad).1).mono (le_max_left _ _))
    (fun a ad => (show Face v a (old v B a) Q from cq a (mem_rows.mp ad).1).mono (le_max_left _ _))
    it' iq

theorem switched (play : Tables v ρ i B k j P Q) (sub : P ⊆ T) :
    Tables v ρ i B k j T Q := by
  have high := Sold.upgrade play k T (fun _ => by
    rw [pair_at_k s.kj]; exact v_mono _ s.nn _ sub)
  obtain ⟨U,shown,pay⟩ := high.showing
  exact (replace_k shown s.kj).sold pay

theorem K_insert (sub : ({f,c} : Finset G) ⊆ T) : Tables v ρ i B k j T {u,d} :=
  s.switched s.both sub

theorem P_insert (sub : ({u,d} : Finset G) ⊆ T) : Tables v ρ i B k j T {f,c} :=
  s.switched (flip_pair s.kd s.jd s.kj s.both) sub


theorem two_choices (tri : Triad v ρ i k j B h c d F P Q T)
    (sale : Sold v (rows ρ i) F (pairBook B k j P Q))
    (low : Tables v ρ i B k j T Q) (cp : Paid v ρ B P) (cq : Paid v ρ B Q)
    (iq : Face v i (max (value v i P) (value v i T)) Q) : False := by
  rcases le_total (value v i P) (value v i T) with e|e
  · rw [max_eq_right e] at iq
    exact s.finish_three tri sale (Face.of_full s.nn e) iq
  rw [max_eq_left e] at iq
  exact s.ordinary_swap tri sale low cp cq (Face.of_full s.nn e) iq

theorem j_choice (tri : Triad v ρ i k j B h c d F P Q T)
    (sale : Sold v (rows ρ i) F (pairBook B k j P Q))
    (via : Via v ρ B k T) (cp : Paid v ρ B P) (cq : Paid v ρ B Q)
    (jp : Face v j (max (value v j Q) (value v j T)) P)
    (it' : Face v i (value v i P) T) (iq : Face v i (value v i P) Q) : False := by
  let H := fun a => if a = j then value v j Q else old v B a
  have low : Sold v (rows ρ i) H (pairBook B k j T Q) :=
    s.one_play via (by intro a _ ne; simp [H,ne]) (by simp [H])
  refine s.swap_three tri sale low ?_ ?_ it' iq
  · intro a ad
    by_cases aj : a = j
    · simpa [H,aj] using jp
    rw [show H a = old v B a by simp [H,aj]]
    exact (show Face v a (old v B a) P from cp _ (mem_rows.mp ad).1).mono (le_max_left _ _)
  · intro a ad
    by_cases aj : a = j
    · subst a
      exact Face.of_full s.nn (le_trans (by simp [H] : value v j Q ≤ H j) (le_max_left _ _))
    rw [show H a = old v B a by simp [H,aj]]
    exact (show Face v a (old v B a) Q from cq _ (mem_rows.mp ad).1).mono (le_max_left _ _)

theorem K_extend (sub : ({f,c} : Finset G) ⊆ T) : Via v ρ B k T := by
  obtain ⟨t,dem,path⟩ := s.viaK
  exact ⟨t,⟨dem.1,dem.2.trans_le (v_mono _ s.nn _ sub)⟩,path⟩

theorem triad (base : ∀ a ∈ rows ρ i, old v B a ≤ F a)
    (stock : Stock3 B i k j c d P Q T)
    (pays : Covered v ρ B h i P) (qays : Covered v ρ B h i Q)
    (tays : Guard v ρ i h F T) : Triad v ρ i k j B h c d F P Q T :=
  ⟨stock,pays.guard.mono base,qays.guard.mono base,tays,
    fun a ad => (aggregate s.nn a (B a)).trans (base a ad)⟩

theorem reserve_check (sale : Tables v ρ i B k j P Q)
    (bill : Covered v ρ B h i R) (cp : Covered v ρ B h i P) (cq : Covered v ρ B h i Q)
    (lc : l ∈ C) (lh : l ≠ h)
    (stock : ∀ g, mark R g + bit l g + mark P g + mark Q g =
      mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g) :
    value v ρ R ≤ v ρ h := by
  by_contra! gt
  have hi := in_packet s.nn i (show h ∈ ({h,l} : Finset G) by simp)
  have base : ∀ a ∈ rows ρ i, old v B a ≤ old v B a := fun _ _ => le_rfl
  refine s.reject2 sale ?_ (bill.stage gt.le hi base)
    ((s.pair_covered s.highI.1 lc lh.symm).stage gt.le hi base)
    (cp.stage gt.le hi base) (cq.stage gt.le hi base)
  intro g
  rw [mark_two lh.symm]
  have := stock g
  omega

theorem one_colour (sale : Sold v (rows ρ i) F (pairBook B k j P Q))
    (tri : Triad v ρ i k j B h c d F P Q T)
    (low : Tables v ρ i B k j T Q)
    (cp : Paid v ρ B P) (cq : Paid v ρ B Q)
    (ij : Face v i (value v i T) Q) : False :=
  s.two_choices tri sale low cp cq (ij.mono (le_max_right _ _))

end Arena
end
#print axioms Arena.two_choices
#print axioms Arena.j_choice
#print axioms Arena.reserve_check
end EFXNPlusFive.Homogeneous.Single
