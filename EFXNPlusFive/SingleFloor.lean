import EFXNPlusFive.SingleLicence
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

def rows (ρ i : I) : Finset I := univ \ {ρ,i}
@[simp] theorem mem_rows : a ∈ rows ρ i ↔ a ≠ ρ ∧ a ≠ i := by simp [rows]

def Face (v : I → G → ℝ) (i : I) (α : ℝ) (R : Finset G) :=
  ∀ g ∈ R, value v i (R.erase g) ≤ α

theorem Face.mono (s : Face v i α R) (le : α ≤ β) :
    Face v i β R := fun _ gr => (s _ gr).trans le

theorem Face.of_full (nn : ∀ i g, 0 ≤ v i g) (pay : value v i R ≤ α) : Face v i α R :=
  fun _ _ => (v_mono v nn _ (erase_subset _ _)).trans pay

theorem Face.own (nn : ∀ i g, 0 ≤ v i g) (i : I) (R : Finset G) :
    Face v i (value v i R) R := Face.of_full nn le_rfl

theorem Face.one (nn : 0 ≤ α) (q : G) : Face v i α {q} := by
  intro g hg
  rw [mem_singleton] at hg
  subst g
  simpa [value] using nn

theorem Face.two (lm : l ≠ m) (hl : v i l ≤ α) (hm : v i m ≤ α) :
    Face v i α {l,m} := by
  intro g hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl
  · simpa [lm,v_one] using hm
  · simpa [erase_insert_of_ne lm,v_one] using hl

theorem Face.three (lm : l ≠ m) (lq : l ≠ q) (mq : m ≠ q)
    (a : value v i {l,m} ≤ α) (b : value v i {l,q} ≤ α) (c : value v i {m,q} ≤ α) :
    Face v i α {l,m,q} := three_heads i lm lq mq a b c

def Stage (v : I → G → ℝ) (ρ i : I) (R Y : Finset G) (F : I → ℝ) (T : Finset G) :=
  Face v ρ (value v ρ R) T ∧ Face v i (value v i Y) T ∧
  ∀ a ∈ rows ρ i, Face v a (F a) T

theorem aggregate (nn : ∀ i g, 0 ≤ v i g) (i : I) (T : Finset G) :
    0 ≤ value v i T := Finset.sum_nonneg (fun g _ => nn i g)

namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem kd : k ∈ rows ρ i := mem_rows.mpr ⟨s.knr,s.ik.symm⟩
theorem jd : j ∈ rows ρ i := mem_rows.mpr ⟨s.jnr,s.ij.symm⟩

theorem bare (rd : r ∈ rows ρ i) (rk : r ≠ k) (rj : r ≠ j) :
    ∃ m ∉ C, B r = {m} := by
  obtain ⟨rn,ri⟩ := mem_rows.mp rd
  apply (s.deck.reserve s.hc).bare
  rw [three_charged_rows s.deck s.hc s.srcI s.srcK s.srcJ s.ik s.ij s.kj]
  simp [rn,ri,rk,rj]

theorem difference (rd : r ∈ rows ρ i) (rk : r ≠ k) (rj : r ≠ j) (lc : l ∈ C) :
    l ∉ B r := by
  obtain ⟨m,mC,eq⟩ := s.bare rd rk rj
  rw [eq,mem_singleton]
  exact fun he => mC (he ▸ lc)

theorem reject (sold : Sold v (rows ρ i) F A)
    (ai : A i = B i) (aρ : A ρ = B ρ)
    (bal : ∀ g, count A g + mark R g + mark Y g =
      count B g + bit h g + mark (B i) g + bit c g + bit d g)
    (hr : Stage v ρ i R Y F R) (hy : Stage v ρ i R Y F Y)
    (others : ∀ a ∈ rows ρ i, Stage v ρ i R Y F (A a) ∨ ∃ q, A a = {q}) :
    False := by
  obtain ⟨σ,fix,pay⟩ := sold
  let L := Function.update A i Y
  let H := Function.update L ρ R
  have ii : σ i = i := fix _ (by simp)
  have rr : σ ρ = ρ := fix _ (by simp)
  have rest (a : I) (ad : a ∈ rows ρ i) : H a = A a := by
    obtain ⟨rn,ri⟩ := mem_rows.mp ad
    simp [H,L,rn,ri]
  apply s.no
  refine finish v (H ∘ σ) ?_ ?_
  · intro g
    rw [count_perm]
    have c₁ := count_up A i Y g
    have c₂ := count_up L ρ R g
    change count L g + _ = _ at c₁
    change count H g + _ = _ at c₂
    have rL : L ρ = {h} := by simp [L,s.inr.symm,aρ,s.deck.fix]
    rw [ai] at c₁
    rw [rL,mark_one] at c₂
    have := s.deck.stock g
    have := bal g
    omega
  intro a m g hg
  simp only [Function.comp_apply] at hg ⊢
  have covered {T : Finset G} (ht : Stage v ρ i R Y F T) (gt : g ∈ T) :
      value v a (T.erase g) ≤ value v a (H (σ a)) := by
    by_cases ar : a = ρ
    · subst a; simpa [H,rr] using ht.1 g gt
    by_cases ai : a = i
    · subst a; simpa [H,L,s.inr,ii] using ht.2.1 g gt
    have ad := mem_rows.mpr ⟨ar,ai⟩
    rw [rest _ (fix.mem ad)]
    exact (ht.2.2 a ad g gt).trans (pay a ad)
  by_cases rn : σ m = ρ
  · have eq : H (σ m) = R := by simp [H,rn]
    rw [eq] at hg ⊢
    exact covered hr hg
  by_cases ri : σ m = i
  · have eq : H (σ m) = Y := by simp [H,L,ri,s.inr]
    rw [eq] at hg ⊢
    exact covered hy hg
  have md := mem_rows.mpr ⟨rn,ri⟩
  rw [rest _ md] at hg ⊢
  rcases others _ md with ok|⟨q,eq⟩
  · exact covered ok hg
  · rw [eq] at hg ⊢
    exact Face.one (aggregate s.nn a _) q g hg

theorem reject2 (sold : Sold v (rows ρ i) F (pairBook B k j P Q))
    (bal : ∀ g, mark R g + mark Y g + mark P g + mark Q g =
      bit h g + mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g)
    (hr : Stage v ρ i R Y F R) (hy : Stage v ρ i R Y F Y)
    (hp : Stage v ρ i R Y F P) (hq : Stage v ρ i R Y F Q) : False := by
  refine s.reject sold (pair_other s.ik s.ij) (pair_other s.knr.symm s.jnr.symm)
    ?_ hr hy ?_
  · intro g
    have α := count_up B k P g
    have β := count_up (Function.update B k P) j Q g
    rw [Function.update_of_ne s.kj.symm] at β
    unfold pairBook
    have := bal g
    omega
  intro a ad
  by_cases ak : a = k
  · left; rw [ak,pair_at_k s.kj]; exact hp
  by_cases aj : a = j
  · left; rw [aj,pair_at_j]; exact hq
  obtain ⟨m,_,eq⟩ := s.bare ad ak aj
  exact Or.inr ⟨m,(pair_other ak aj).trans eq⟩

theorem reject3 (rd : r ∈ rows ρ i) (rk : r ≠ k) (rj : r ≠ j)
    (sold : Sold v (rows ρ i) F (extra B k j r P Q T))
    (bal : ∀ g, mark R g + mark Y g + mark P g + mark Q g + mark T g =
      bit h g + mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g + mark (B r) g)
    (hr : Stage v ρ i R Y F R) (hy : Stage v ρ i R Y F Y)
    (hp : Stage v ρ i R Y F P) (hq : Stage v ρ i R Y F Q)
    (ht : Stage v ρ i R Y F T) : False := by
  obtain ⟨rn,ri⟩ := mem_rows.mp rd
  refine s.reject sold (by simp [extra,pairBook,s.ik,s.ij,ri.symm])
    (by simp [extra,pairBook,s.knr.symm,s.jnr.symm,rn.symm]) ?_ hr hy ?_
  · intro g
    have α := count_up B k P g
    have β := count_up (Function.update B k P) j Q g
    have γ := count_up (pairBook B k j P Q) r T g
    rw [Function.update_of_ne s.kj.symm] at β
    rw [pair_other rk rj] at γ
    unfold pairBook at γ
    unfold extra pairBook
    have := bal g
    omega
  intro a ad
  by_cases ar : a = r
  · left; simpa [ar,extra] using ht
  rw [extra,Function.update_of_ne ar]
  by_cases ak : a = k
  · left; rw [ak,pair_at_k s.kj]; exact hp
  by_cases aj : a = j
  · left; rw [aj,pair_at_j]; exact hq
  obtain ⟨m,_,eq⟩ := s.bare ad ak aj
  exact Or.inr ⟨m,(pair_other ak aj).trans eq⟩

end Arena
end
#print axioms Arena.reject
#print axioms Arena.reject2
#print axioms Arena.reject3
end EFXNPlusFive.Homogeneous.Single
