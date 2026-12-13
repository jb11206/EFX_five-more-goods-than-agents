import EFXNPlusFive.CommonDepositNone

/-! [1236] §1. Simultaneous exterior and interior shifts. Each exposed bare label is billed at every recipient, including all three special rows. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

variable {ρ : Equiv.Perm I} {l : I} {f n : G} {M K T : Finset G}

namespace Deposit
variable (D : Deposit v C rank O p t m h u g a b k z w A σ)
include D

theorem start_finish (U : Starting v O t m a u d f)
    (cover : ∀ l ∈ ({w,f,z,h,b} : Finset G), l ∈ P ∨ l ∈ T ∨ l ∈ M)
    (size : P.card + T.card + M.card ≤ 5)
    (outside : ∀ l, InX v O p t l → v l f ≤ value v l (A l))
    (exposed : r = f ∨ r = w)
    (pp : v p h ≤ value v p P) (pr : v p r ≤ value v p P)
    (tt : value v t (O t) ≤ value v t T) (tr : v t r ≤ value v t T)
    (mm : v m h ≤ value v m M) (mr : v m r ≤ value v m M)
    (bill : ∀ i (n : ℝ), v i h ≤ n → v i r ≤ n →
      Heads v i P n ∧ Heads v i T n ∧ Heads v i M n) : False := by
  obtain ⟨τ,fp,ft,fm,fix,rise⟩ := Starting.shift D.toTwoLow D.inside U
  obtain ⟨pt,pm,tm⟩ := distinct D.paid
  have y := U.path.1
  have dp : d ≠ p := fun eq => D.outside (eq ▸ y.1)
  have off : d ∉ ({p,t,m} : Finset I) := by simp [dp,y.2.1,y.2.2]
  have neq : d ≠ σ p := fun eq => D.pose.frozen.out D.outside (eq ▸ y.1)
  have cov (l : G) (hl : l ∈ insert f (insert w C)) :
      l ∈ Alt O t g z ∨ l ∈ T ∨ l ∈ M ∨ l ∈ P ∨ l ∈ ({a,u} : Finset G) := by
    by_cases own : l ∈ ({w,f,z,h,b} : Finset G)
    · rcases cover l own with hp|ht|hm
      · exact .inr (.inr (.inr (.inl hp)))
      · exact .inr (.inl ht)
      · exact .inr (.inr (.inl hm))
    simp only [mem_insert,mem_singleton] at own hl
    have hc : l ∈ C := by tauto
    have old := ((D.spent D.zt).cover l).mp hc
    simp only [mem_insert,mem_singleton] at old ⊢
    tauto
  have small : (Alt O t g z).card + T.card + M.card + P.card + ({a,u} : Finset G).card ≤ 10 := by
    rw [D.alt_three D.zt,card_pair D.cu]
    omega
  let V := board (swapIn (swapIn O (σ p) P) d {a,u}) p t m (Alt O t g z) T M ∘ (τ.trans σ)
  have atp : V p = P := by
    have n := D.away_slot
    simp only [mem_insert,mem_singleton,not_or] at n
    simp [V,board,fp,n.1,n.2.1,n.2.2,neq.symm,swapIn]
  have att : V t = T := by simp [V,ft,D.pose.frozen.hole,board,pt.symm]
  have atm : V m = M := by simp [V,fm,D.pose.frozen _ D.inside,board,pm.symm,tm.symm]
  have more (i) (hi : i ∉ ({p,t,m} : Finset I)) : value v i (A i) ≤ value v i (V i) := by
    simp only [mem_insert,mem_singleton,not_or] at hi
    by_cases ti : Home v O t i
    · have yi : InsideY v O t m i := ⟨ti,hi.2⟩
      have yt : InsideY v O t m (τ i) := by
        by_contra out
        exact out (by rw [τ.injective (fix _ out)];exact yi)
      have np : τ i ≠ p := fun eq => hi.1 (τ.injective (eq.trans fp.symm))
      have nr : τ i ≠ σ p := fun eq => D.pose.frozen.out D.outside (eq ▸ yt.1)
      rw [D.pose.home i ti]
      simpa only [V,Function.comp_apply,Equiv.trans_apply,D.pose.frozen _ yt.1,board,
        ite_eq_right np,ite_eq_right yt.2.1,ite_eq_right yt.2.2,swapIn,ite_eq_right nr] using rise i
    have nτ := fix i (fun yi => ti yi.1)
    have nt : σ i ≠ t := fun e => ti (by rw [σ.injective (e.trans D.pose.frozen.hole.symm)];exact .refl)
    have nm : σ i ≠ m := fun e => hi.2.2 (σ.injective (e.trans (D.pose.frozen _ D.inside).symm))
    have nd : σ i ≠ d := fun e => D.pose.frozen.out ti (e ▸ y.1)
    by_cases ip : σ i = p
    · simp [D.pose.left ip,V,nτ,ip,board]
    simp [D.pose.aside ip nm,V,nτ,board,ip,nt,nm,nd,swapIn,hi.1]
  have costs (i : I) : v i h ≤ value v i (V i) ∧ v i r ≤ value v i (V i) ∧
      Heads v i (Alt O t g z) (value v i (V i)) := by
    by_cases tri : i ∈ ({p,t,m} : Finset I)
    · simp only [mem_insert,mem_singleton] at tri
      rcases tri with eq|eq|eq
      · subst i; rw [atp];exact ⟨pp,pr,Heads.raise D.p_bound pp⟩
      · subst i; rw [att];exact ⟨(D.setup.cap t).trans tt,tr,Heads.raise (D.alt_heads D.zt t) tt⟩
      · subst i; rw [atm];exact ⟨mm,mr,Heads.raise D.m_bound mm⟩
    have gain := more i tri
    have old := (D.pose.rise i).trans gain
    refine ⟨(D.setup.cap i).trans old,?_,Heads.raise (D.alt_heads D.zt i) old⟩
    simp only [mem_insert,mem_singleton,not_or] at tri
    rcases exposed with eq|eq
    · rw [eq]
      by_cases ti : Home v O t i
      · exact (U.privateR i ti tri.2.1).trans old
      exact (outside i ⟨tri.1,ti⟩).trans gain
    rw [eq];exact (D.current i).trans gain
  apply Swing.close5 D.trial D.away_slot D.original off neq U.held cov small (τ.trans σ)
  intro i
  obtain ⟨hh,rr,alt⟩ := costs i
  obtain ⟨bp,bt,bm⟩ := bill i _ hh rr
  exact ⟨alt,bt,bm,bp,Heads.raise (D.at_high (D.pc D.cp) D.uc i) hh⟩

end Deposit
#print axioms Deposit.start_finish
end
end EFXNPlusFive.CommonTopMenu
