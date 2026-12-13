import EFXNPlusFive.SingleOverload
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

/-- Reachability restricted to actual market seats. -/
def zone (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (w : I) (D : Finset I) : Finset I := by
  classical
  exact D.filter (Walk (Edge v ρ B) w)

@[simp] theorem mem_zone : a ∈ zone v ρ B w D ↔ a ∈ D ∧ Walk (Edge v ρ B) w a := by
  classical
  simp [zone]

theorem zone_sub (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (w : I) (D : Finset I) :
    zone v ρ B w D ⊆ D := fun _ ad => (mem_zone.mp ad).1

/-- All articles other than w's slot are inaccessible from w. -/
def Lone (v : I → G → ℝ) (ρ i : I) (B : I → Finset G) (w : I) (A : I → Finset G) :=
  ∀ a ∈ rows ρ i, a ≠ w → A a = B a ∨ (Novel B ρ i (A a) ∧ ¬Via v ρ B w (A a))

/-- Preserve a whole component of an actual assignment, replacing the
complement with a new matching on the very same complementary slots. -/
theorem stitch (_fix : Within D σ)
    (pay : ∀ a ∈ D, F a ≤ value v a (A (σ a)))
    (sub : L ⊆ D) (maps : ∀ a ∈ L, σ a ∈ L)
    (shelf : ∀ a ∈ L, V a = A a)
    (other : Sold v (D \ L) F V) :
    ∃ τ : Equiv.Perm I, Within D τ ∧ (∀ a ∈ D, F a ≤ value v a (V (τ a))) ∧
      ∀ a ∈ L, V (τ a) = A (σ a) := by
  obtain ⟨δ,dFix,dEq⟩ := part σ L maps
  obtain ⟨π,pFix,pPay⟩ := other
  have same (a : I) (al : a ∈ L) : V ((δ.trans π) a) = A (σ a) := by
    rw [Equiv.trans_apply,dEq _ al,pFix _ (fun eq => (mem_sdiff.mp eq).2 (maps _ al)),shelf _ (maps _ al)]
  refine ⟨δ.trans π,?_,?_,same⟩
  · intro a ad
    rw [Equiv.trans_apply,dFix _ (fun al => ad (sub al)),pFix _ (fun eq => ad (mem_sdiff.mp eq).1)]
  intro a ad
  by_cases al : a ∈ L
  · rw [same _ al]; exact pay _ ad
  rw [Equiv.trans_apply,dFix _ al]
  exact pPay a (mem_sdiff.mpr ⟨ad,al⟩)


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem zone_locked (wd : w ∈ rows ρ i) (lone : Lone v ρ i B w A)
    (fix : Within (rows ρ i) σ) (pay : ∀ a ∈ rows ρ i, old v B a ≤ value v a (A (σ a))) :
    (∀ a ∈ zone v ρ B w (rows ρ i), σ a ∈ zone v ρ B w (rows ρ i)) ∧
    (∀ a ∈ zone v ρ B w (rows ρ i), a ≠ w → A a = B a) := by
  have assigned (a : I) (az : a ∈ zone v ρ B w (rows ρ i)) (nw : σ a ≠ w) :
      A (σ a) = B (σ a) := by
    obtain ⟨ad,path⟩ := mem_zone.mp az
    rcases lone _ (fix.mem ad) nw with old|⟨nov,miss⟩
    · exact old
    have lt := lt_of_le_of_ne (pay _ ad) (fun e => nov _ ad (s.gen a e))
    exact False.elim (miss ⟨a,⟨(mem_rows.mp ad).1,lt⟩,path⟩)
  have maps (a : I) (az : a ∈ zone v ρ B w (rows ρ i)) :
      σ a ∈ zone v ρ B w (rows ρ i) := by
    obtain ⟨ad,path⟩ := mem_zone.mp az
    by_cases aw : σ a = w
    · rw [aw]; exact mem_zone.mpr ⟨wd,.refl⟩
    refine mem_zone.mpr ⟨fix.mem ad,?_⟩
    have le := pay _ ad
    rw [assigned _ az aw] at le
    rcases le.eq_or_lt with eq|lt
    · have same := s.gen a eq
      obtain ⟨g,ga⟩ : (B a).Nonempty := by
        rcases s.deck.form a (mem_rows.mp ad).1 with ⟨q,_,eq⟩|pair
        · simp [eq]
        exact card_pos.mp (by rw [pair.1]; decide)
      have id := s.deck.distinct ga (show g ∈ B (σ a) from same ▸ ga)
      exact id ▸ path
    exact path.tail ⟨(mem_rows.mp ad).1,(mem_rows.mp (fix.mem ad)).1,lt⟩
  refine ⟨maps,?_⟩
  intro a az aw
  have pre : σ.symm a ∈ zone v ρ B w (rows ρ i) :=
    (closed_iff σ _ maps (σ.symm a)).mp (by simpa using az)
  simpa using assigned _ pre (by simpa using aw)

/-- Reset precisely one source and its forward cone. Every other slot
is left untouched. The price condition is required only after proving
that all other active slots lie outside that cone. -/
theorem fresh (sub : ∀ a, Walk (Edge v ρ B) w a → a ∈ rows ρ i)
    (lone : Lone v ρ i B w A) (new : Via v ρ B w T)
    (sold : Sold v (rows ρ i) F A) (base : ∀ a ∈ rows ρ i, old v B a ≤ F a)
    (cheap : (∀ a, Walk (Edge v ρ B) w a → a ≠ w → A a = B a) →
      ∀ a, Walk (Edge v ρ B) w a → F a ≤ old v B a) :
    Sold v (rows ρ i) F (Function.update A w T) := by
  obtain ⟨σ,fix,pay⟩ := sold
  obtain ⟨maps,ordinary⟩ := s.zone_locked (sub w .refl) lone fix
    (fun a ad => (base _ ad).trans (pay _ ad))
  let D := rows ρ i
  let L := zone v ρ B w D
  have sl : L ⊆ D := zone_sub _ _ _ _ _
  have low := cheap (fun a wa => ordinary a (mem_zone.mpr ⟨sub a wa,wa⟩))
  have inside : Sold v L F (Function.update A w T) := by
    obtain ⟨t,dem,wt⟩ := new
    refine Sold.mono (F := old v B) ?_ (fun a az => low a (mem_zone.mp az).2)
    refine route_sale s.clear wt (fun a wa _ => mem_zone.mpr ⟨sub _ wa,wa⟩)
      (by rw [Function.update_self]; exact dem.2.le) ?_
    intro a az aw
    rw [Function.update_of_ne aw]; exact ordinary a az aw
  have outside : Sold v (D \ L) F (Function.update A w T) := by
    apply (Sold.split fix pay sl maps).2.agree
    intro a ha
    exact Function.update_of_ne (fun eq => (mem_sdiff.mp ha).2
      (show a ∈ L by rw [eq]; exact mem_zone.mpr ⟨sub w .refl,.refl⟩)) _ _
  have dis : Disjoint L (D \ L) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have ans := inside.join outside dis
  rwa [union_sdiff_of_subset sl] at ans


theorem fresh_tariff (sub : ∀ a, Walk (Edge v ρ B) w a → a ∈ rows ρ i)
    (fr : Free C ρ i B k j r m) (rw' : r ≠ w)
    (lone : Lone v ρ i B w A) (new : Via v ρ B w T)
    (sold : Sold v (rows ρ i) (tariff v B m) A)
    (nov : Novel B ρ i (A r)) :
    Sold v (rows ρ i) (tariff v B m) (Function.update A w T) := by
  refine s.fresh sub lone new sold (fun _ _ => tariff_le _ _ _ _) ?_
  intro ordinary a wa
  apply max_le le_rfl
  by_contra! gt
  have ar : Edge v ρ B a r := ⟨(mem_rows.mp (sub a wa)).1,(mem_rows.mp fr.rd).1,
    by rw [fr.eq,v_one]; exact gt⟩
  exact nov _ fr.rd (ordinary r (wa.tail ar) rw').symm

theorem fresh_pair_j (nov : Novel B ρ i P) (miss : ¬Via v ρ B j P)
    (sale : Sold v (rows ρ i) F (pairBook B k j P Q)) (new : Via v ρ B j T)
    (base : ∀ a ∈ rows ρ i, old v B a ≤ F a)
    (cheap : ∀ a, Walk (Edge v ρ B) j a → F a ≤ old v B a) :
    Sold v (rows ρ i) F (pairBook B k j P T) := by
  have lone : Lone v ρ i B j (pairBook B k j P Q) := by
    intro a _ aj
    by_cases ak : a = k
    · rw [ak,pair_at_k s.kj]; exact Or.inr ⟨nov,miss⟩
    exact Or.inl (pair_other ak aj)
  simpa [pairBook] using s.fresh (fun _ ja => s.j_rows ja) lone new sale base (fun _ => cheap)

theorem fresh_pair_k (nov : Novel B ρ i Q) (miss : ¬Via v ρ B k Q)
    (sale : Sold v (rows ρ i) F (pairBook B k j P Q)) (new : Via v ρ B k T)
    (base : ∀ a ∈ rows ρ i, old v B a ≤ F a)
    (cheap : ∀ a, Walk (Edge v ρ B) k a → F a ≤ old v B a) :
    Sold v (rows ρ i) F (pairBook B k j T Q) := by
  have lone : Lone v ρ i B k (pairBook B k j P Q) := by
    intro a _ ak
    by_cases aj : a = j
    · rw [aj,pair_at_j]; exact Or.inr ⟨nov,miss⟩
    exact Or.inl (pair_other ak aj)
  apply (s.fresh (fun _ ka => s.k_rows ka) lone new sale base (fun _ => cheap)).agree
  intro a _
  by_cases ak : a = k
  · simp [ak,s.kj]
  rw [Function.update_of_ne ak]
  by_cases aj : a = j <;> simp [ak,aj,pairBook]

theorem fresh_j (fr : Free C ρ i B k j r m)
    (nov : Novel B ρ i T) (miss : ¬Via v ρ B j T)
    (sale : Sold v (rows ρ i) (tariff v B m) (extra B k j r {f,c} P T)) :
    Sold v (rows ρ i) (tariff v B m) (extra B k j r {f,c} {u,d} T) := by
  have lone : Lone v ρ i B j (extra B k j r {f,c} P T) := by
    intro a _ aj
    by_cases ar : a = r
    · rw [ar,extra,Function.update_self]; exact Or.inr ⟨nov,miss⟩
    rw [extra,Function.update_of_ne ar]
    by_cases ak : a = k
    · rw [ak,pair_at_k s.kj]; exact Or.inr ⟨s.novelK,s.onlyK.ban s.srcJ s.kj.symm⟩
    exact Or.inl (pair_other ak aj)
  apply (s.fresh_tariff (fun _ ja => s.j_rows ja) fr fr.rj lone s.viaP sale
    (by simp [extra,nov])).agree
  intro a _
  by_cases aj : a = j
  · simp [aj,extra,fr.rj.symm]
  rw [Function.update_of_ne aj]
  by_cases ar : a = r <;> simp [aj,ar,extra,pairBook]

theorem fresh_k (fr : Free C ρ i B k j r m)
    (nov : Novel B ρ i T) (miss : ¬Via v ρ B k T)
    (sale : Sold v (rows ρ i) (tariff v B m) (extra B k j r P {u,d} T)) :
    Sold v (rows ρ i) (tariff v B m) (extra B k j r {f,c} {u,d} T) := by
  have lone : Lone v ρ i B k (extra B k j r P {u,d} T) := by
    intro a _ ak
    by_cases ar : a = r
    · rw [ar,extra,Function.update_self]; exact Or.inr ⟨nov,miss⟩
    rw [extra,Function.update_of_ne ar]
    by_cases aj : a = j
    · rw [aj,pair_at_j]; exact Or.inr ⟨s.novelP,s.onlyP.ban s.srcK s.kj⟩
    exact Or.inl (pair_other ak aj)
  apply (s.fresh_tariff (fun _ ka => s.k_rows ka) fr fr.rk lone s.viaK sale
    (by simp [extra,nov])).agree
  intro a _
  by_cases ak : a = k
  · simp [ak,extra,fr.rk.symm,s.kj]
  rw [Function.update_of_ne ak]
  by_cases ar : a = r
  · simp [ar,extra]
  rw [extra,extra,Function.update_of_ne ar,Function.update_of_ne ar]
  by_cases aj : a = j <;> simp [ak,aj,pairBook]

end Arena
end
#print axioms Arena.fresh_j
#print axioms Arena.fresh_k
#print axioms Arena.fresh_pair_k
#print axioms stitch
end EFXNPlusFive.Homogeneous.Single
