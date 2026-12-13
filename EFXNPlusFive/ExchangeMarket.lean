import EFXNPlusFive.ExchangePaths

/-!
# Finite paid markets with two occupied article slots
A receipt has a physical slot and a row. An overload uses a third
slot and releases precisely the old packet there. Ranking is by a
preferred group's sum first and then by the whole occupied market.
-/
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Exchange
open Finset Quartet
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [DecidableEq I]
  {D L : Finset I} {σ τ : Equiv.Perm I}
  {i j k r t w a b : I} {v : I → G → ℝ}
  {B A U V X : I → Finset G} {R S T P Q : Finset G}
  {F : I → ℝ} {ok : Finset G → Finset G → Prop}

def pairBook (B : I → Finset G) (k j : I) (R S : Finset G) :=
  Function.update (Function.update B k R) j S

def extra (B : I → Finset G) (k j r : I) (R S T : Finset G) :=
  Function.update (pairBook B k j R S) r T

@[simp] theorem pair_at_k (kj : k ≠ j) : pairBook B k j R S k = R := by simp [pairBook,kj]
@[simp] theorem pair_at_j : pairBook B k j R S j = S := by simp [pairBook]
theorem pair_other (ik : i ≠ k) (ij : i ≠ j) : pairBook B k j R S i = B i := by
  simp [pairBook,ik,ij]

def Shown (D : Finset I) (A U : I → Finset G) :=
  ∃ σ : Equiv.Perm I, Within D σ ∧ ∀ i, U i = A (σ i)

def Pays (v : I → G → ℝ) (D : Finset I) (F : I → ℝ) (U : I → Finset G) :=
  ∀ i ∈ D, F i ≤ value v i (U i)

theorem Shown.sold (s : Shown D A U) (pay : Pays v D F U) : Sold v D F A := by
  obtain ⟨σ,hσ,h⟩ := s
  exact ⟨σ,hσ,fun i hi => by rw [← h i]; exact pay _ hi⟩

theorem Sold.showing (s : Sold v D F A) : ∃ U, Shown D A U ∧ Pays v D F U := by
  obtain ⟨σ,hσ,h⟩ := s
  exact ⟨A ∘ σ,⟨σ,hσ,fun _ => rfl⟩,h⟩

theorem Shown.permute (s : Shown D A U) (hτ : Within D τ)
    (eq : ∀ i, B (τ i) = A i) : Shown D B U := by
  obtain ⟨σ,hσ,h⟩ := s
  exact ⟨σ.trans τ,hσ.trans hτ,fun i => (h i).trans (eq _).symm⟩

theorem display_switch (hσ : Within D σ) (h : ∀ i, U i = A (σ i))
    (T : Finset G) (i : I) :
    Shown D (Function.update A (σ i) T) (Function.update U i T) := by
  refine ⟨σ,hσ,?_⟩
  intro j
  by_cases ji : j = i
  · subst j; simp
  simp [ji,σ.injective.ne ji,h]

theorem display_take (hσ : Within D σ) (h : ∀ i, U i = A (σ i))
    (eq : σ i = j) (T : Finset G) :
    Shown D (Function.update A j T) (Function.update U i T) := by
  rw [← eq]
  exact display_switch hσ h T i

theorem Pays.switch (pay : Pays v D F U) (better : value v i (U i) < value v i T) :
    Pays v D F (Function.update U i T) := by
  intro j jd
  by_cases ji : j = i
  · subst j; simpa using (pay _ jd).trans better.le
  simpa [ji] using pay _ jd

def total (v : I → G → ℝ) (D : Finset I) (U : I → Finset G) :=
  ∑ i ∈ D, value v i (U i)

def Higher (v : I → G → ℝ) (D L : Finset I) (U V : I → Finset G) :=
  total v L U < total v L V ∨
  total v L U = total v L V ∧ total v D U < total v D V

theorem Higher.trans (h : Higher v D L U V) (h' : Higher v D L V X) :
    Higher v D L U X := by
  rcases h with h|⟨eq,h⟩ <;> rcases h' with h'|⟨eq',h'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_eq eq')
  · exact Or.inl (eq.trans_lt h')
  · exact Or.inr ⟨eq.trans eq',h.trans h'⟩

theorem strict_priority (sub : L ⊆ D) (id : i ∈ D)
    (better : value v i (U i) < value v i T) :
    Higher v D L U (Function.update U i T) := by
  have weak (j : I) (_ : j ∈ D) :
      value v j (U j) ≤ value v j (Function.update U i T j) := by
    by_cases ji : j = i
    · subst j; simpa using better.le
    simp [ji]
  have le : total v L U ≤ total v L (Function.update U i T) :=
    sum_le_sum (fun j jl => weak j (sub jl))
  rcases le.eq_or_lt with he|lt
  · exact Or.inr ⟨he,sum_lt_sum weak ⟨i,id,by simpa using better⟩⟩
  exact Or.inl lt

theorem first_priority {D : Finset I} (il : i ∈ L)
    (weak : ∀ j ∈ L, value v j (U j) ≤ value v j (V j))
    (strict : value v i (U i) < value v i (V i)) :
    Higher v D L U V :=
  Or.inl (sum_lt_sum weak ⟨i,il,strict⟩)

def Two (v : I → G → ℝ) (D : Finset I) (B : I → Finset G) (k j : I)
    (ok : Finset G → Finset G → Prop) (U : I → Finset G) :=
  Pays v D (old v B) U ∧ ∃ R S, ok R S ∧ Shown D (pairBook B k j R S) U

def Three (v : I → G → ℝ) (D : Finset I) (B : I → Finset G) (k j : I)
    (R S T : Finset G) (U : I → Finset G) :=
  Pays v D (old v B) U ∧
    ∃ r ∈ D, r ≠ k ∧ r ≠ j ∧ Shown D (extra B k j r R S T) U

def Best (v : I → G → ℝ) (D L : Finset I) (Y : (I → Finset G) → Prop) (U : I → Finset G) :=
  Y U ∧ ∀ V, Y V → ¬ Higher v D L U V

theorem best_exists [Fintype G] [DecidableEq G] (v : I → G → ℝ) (D L : Finset I)
    (Y : (I → Finset G) → Prop) (seed : ∃ U, Y U) : ∃ U, Best v D L Y U := by
  classical
  let S := univ.filter Y
  obtain ⟨u,yu⟩ := seed
  have us : u ∈ S := mem_filter.mpr ⟨mem_univ _,yu⟩
  obtain ⟨p,ps,first⟩ := exists_max_image S (total v L) ⟨u,us⟩
  let H := S.filter (fun V => total v L V = total v L p)
  have ph : p ∈ H := mem_filter.mpr ⟨ps,rfl⟩
  obtain ⟨q,qh,last⟩ := exists_max_image H (total v D) ⟨p,ph⟩
  obtain ⟨qs,eq⟩ := mem_filter.mp qh
  refine ⟨q,(mem_filter.mp qs).2,?_⟩
  intro V yv h
  have vs : V ∈ S := mem_filter.mpr ⟨mem_univ _,yv⟩
  rcases h with lt|⟨eq',lt⟩
  · exact lt.not_ge ((first _ vs).trans_eq eq.symm)
  · exact lt.not_ge (last _ (mem_filter.mpr ⟨vs,eq'.symm.trans eq⟩))

theorem Shown.exchange_slot (s : Shown D A U)
    (id : i ∈ D) (jd : j ∈ D) (_ne : i ≠ j)
    (atI : B i = A j) (atJ : B j = A i)
    (other : ∀ a, a ≠ i → a ≠ j → B a = A a) :
    Shown D B U := by
  apply s.permute (Within.swap id jd)
  intro a
  by_cases ai : a = i
  · subst a; simpa using atJ
  by_cases aj : a = j
  · subst a; simpa using atI
  rw [Equiv.swap_apply_of_ne_of_ne ai aj]
  exact other a ai aj

theorem swap_pair (s : Shown D (pairBook B k j R S) U)
    (kd : k ∈ D) (jd : j ∈ D) (kj : k ≠ j) :
    Shown D (pairBook B k j S R) U := by
  apply s.exchange_slot kd jd kj
  · simp [pairBook,kj]
  · simp [pairBook,kj]
  · intro i ik ij; simp [pairBook,ik,ij]

theorem replace_k (s : Shown D (Function.update (pairBook B k j R S) k T) U)
    (kj : k ≠ j) : Shown D (pairBook B k j T S) U := by
  have e : Function.update (pairBook B k j R S) k T = pairBook B k j T S := by
    funext i
    by_cases ik : i = k
    · subst i; simp [pairBook,kj]
    by_cases ij : i = j <;> simp [pairBook,ik,ij,kj.symm]
  rwa [e] at s

theorem replace_j (s : Shown D (Function.update (pairBook B k j R S) j T) U) :
    Shown D (pairBook B k j R T) U := by
  simpa [pairBook] using s

theorem drop_k (s : Shown D (Function.update (extra B k j r R S T) k (B r)) U)
    (kd : k ∈ D) (rd : r ∈ D) (kj : k ≠ j) (rk : r ≠ k) (rj : r ≠ j) :
    Shown D (pairBook B k j T S) U := by
  apply s.exchange_slot kd rd rk.symm
  · simp [extra,pairBook,kj,rk]
  · simp [extra,pairBook,rj,rk]
  · intro i ik ir; by_cases ij : i = j <;> simp [extra,pairBook,ik,ir,ij,kj.symm,rj.symm]

theorem drop_j (s : Shown D (Function.update (extra B k j r R S T) j (B r)) U)
    (jd : j ∈ D) (rd : r ∈ D) (rk : r ≠ k) (rj : r ≠ j) :
    Shown D (pairBook B k j R T) U := by
  apply s.exchange_slot jd rd rj.symm
  · simp [extra,pairBook,rj]
  · simp [extra,pairBook,rj,rk]
  · intro i ij ir; simp [extra,pairBook,ij,ir]

theorem drop_r (s : Shown D (Function.update (extra B k j r R S T) r (B r)) U)
    (rk : r ≠ k) (rj : r ≠ j) : Shown D (pairBook B k j R S) U := by
  have e : Function.update (extra B k j r R S T) r (B r) = pairBook B k j R S := by
    funext i
    by_cases ir : i = r
    · subst i; simp [pairBook,rk,rj]
    simp [extra,ir]
  rwa [e] at s

theorem change_release (s : Shown D (Function.update (extra B k j r R S T) i (B r)) U)
    (id : i ∈ D) (rd : r ∈ D) (rk : r ≠ k) (rj : r ≠ j) (ir : i ≠ r) :
    Shown D (extra B k j i R S T) U := by
  apply s.exchange_slot id rd ir
  · simp [extra,ir.symm]
  · simp [extra,pairBook,rj,rk,ir.symm]
  · intro a ai ar; simp [extra,ai,ar]

def Licence (v : I → G → ℝ) (D : Finset I) (B : I → Finset G) (k j : I)
    (ok : Finset G → Finset G → Prop) (R S : Finset G) :=
  Sold v D (old v B) (pairBook B k j R S) → ok R S

def Blocked (v : I → G → ℝ) (D : Finset I) (B : I → Finset G) (k j : I)
    (R S T : Finset G) :=
  ∀ r ∈ D, r ≠ k → r ≠ j →
    ¬Sold v D (fun i => max (old v B i) (value v i (B r))) (extra B k j r R S T)

theorem Licence.play (lic : Licence v D B k j ok R S) (pay : Pays v D (old v B) U)
    (s : Shown D (pairBook B k j R S) U) :
    Two v D B k j ok U := ⟨pay,R,S,lic (s.sold pay),s⟩

structure Market (v : I → G → ℝ) (D L : Finset I) (B : I → Finset G) (k j : I)
    (ok : Finset G → Finset G → Prop) (U : I → Finset G) : Prop where
  sub : L ⊆ D
  kd : k ∈ D
  jd : j ∈ D
  kj : k ≠ j
  max : Best v D L (Two v D B k j ok) U

variable [Fintype G] [DecidableEq G]

theorem market_exists (sub : L ⊆ D) (kd : k ∈ D) (jd : j ∈ D) (kj : k ≠ j)
    (legal : ok R S) (start : Sold v D (old v B) (pairBook B k j R S)) :
    ∃ U, Market v D L B k j ok U := by
  obtain ⟨U,showU,pay⟩ := start.showing
  obtain ⟨V,best⟩ := best_exists v D L (Two v D B k j ok) ⟨U,pay,R,S,legal,showU⟩
  exact ⟨V,sub,kd,jd,kj,best⟩

namespace Market
variable (m : Market v D L B k j ok U)
include m

theorem paid : Pays v D (old v B) U := m.max.1.1

theorem no_overload
    (rs : Licence v D B k j ok R S)
    (ts : Licence v D B k j ok T S)
    (rt : Licence v D B k j ok R T)
    (blocked : Blocked v D B k j R S T)
    (play : Three v D B k j R S T V) (gain : Higher v D L U V) : False := by
  classical
  obtain ⟨X,⟨⟨pay,r,rd,rk,rj,shown⟩,gainX⟩,maxX⟩ := best_exists v D L
    (fun X => Three v D B k j R S T X ∧ Higher v D L U X) ⟨V,play,gain⟩
  apply blocked r rd rk rj
  obtain ⟨σ,fix,eq⟩ := shown
  refine Shown.sold ⟨σ,fix,eq⟩ ?_
  intro a ad
  apply max_le (pay a ad)
  by_contra! win
  have improve := strict_priority m.sub ad win
  have gain' := gainX.trans improve
  have pay' := pay.switch win
  have new := display_switch fix eq (B r) a
  by_cases ak : σ a = k
  · rw [ak] at new
    exact m.max.2 _ (ts.play pay' (drop_k new m.kd rd m.kj rk rj)) gain'
  by_cases aj : σ a = j
  · rw [aj] at new
    exact m.max.2 _ (rt.play pay' (drop_j new m.jd rd rk rj)) gain'
  by_cases ar : σ a = r
  · rw [ar] at new
    exact m.max.2 _ (rs.play pay' (drop_r new rk rj)) gain'
  have fresh := change_release new (fix.mem ad) rd rk rj ar
  exact maxX _ ⟨⟨pay',σ a,fix.mem ad,ak,aj,fresh⟩,gain'⟩ improve

theorem test
    (shown : Shown D (pairBook B k j R S) U)
    (rs : Licence v D B k j ok R S)
    (ts : Licence v D B k j ok T S)
    (rt : Licence v D B k j ok R T)
    (blocked : Blocked v D B k j R S T) (a : I) (ad : a ∈ D) :
    value v a T ≤ value v a (U a) := by
  by_contra! win
  obtain ⟨σ,fix,eq⟩ := shown
  have pay' := m.paid.switch win
  have improve := strict_priority m.sub ad win
  have new := display_switch fix eq T a
  by_cases ak : σ a = k
  · rw [ak] at new
    exact m.max.2 _ (ts.play pay' (replace_k new m.kj)) improve
  by_cases aj : σ a = j
  · rw [aj] at new
    exact m.max.2 _ (rt.play pay' (replace_j new)) improve
  exact m.no_overload rs ts rt blocked ⟨pay',σ a,fix.mem ad,ak,aj,new⟩ improve

end Market
end
#print axioms best_exists
#print axioms market_exists
#print axioms Market.no_overload
#print axioms Market.test
end EFXNPlusFive.Exchange
