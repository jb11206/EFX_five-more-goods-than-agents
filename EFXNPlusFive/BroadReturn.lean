import EFXNPlusFive.BroadDesk

/-! Add a separate physical path to any old-price two-article sale.
A moved seat has a path from k or j by the actual permutation, so the
entire reverse cone of the independent buyer remains untouched. -/
namespace EFXNPlusFive.Homogeneous.Broad
open Finset Quartet Exchange Single
open ProtectedStop (PairSource Sole CycleFrame Cycle PhysicalOffer Offered BroadFrame
  source_only three_charged_rows high_cone named_pair walk_away)

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}
  {D L : Finset I} {F H : I → ℝ} {U V A : I → Finset G} {S Z : Finset G}
  {σ : Equiv.Perm I} {α β : ℝ}


theorem triad_mono (h : Triad v R S T a α) (le : α ≤ β) : Triad v R S T a β :=
  ⟨h.1.mono le,h.2.1.mono le,h.2.2.mono le⟩

theorem return_path (deck : Deck v C h ρ B c d) (hc : C.card = 9)
    (nn : ∀ a g, 0 ≤ v a g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (gen : ∀ a, Function.Injective (value v a)) (clear : Clear (Edge v ρ B))
    (si : PairSource v ρ B i) (sk : PairSource v ρ B k) (sj : PairSource v ρ B j)
    (ik : i ≠ k) (ij : i ≠ j) (kj : k ≠ j)
    (path : Walk (Edge v ρ B) i t) (nk : ¬Walk (Edge v ρ B) k t)
    (nj : ¬Walk (Edge v ρ B) j t)
    (sold : Sold v (rows ρ i) F (pairBook B k j S T))
    (floor : ∀ a ∈ rows ρ i, old v B a ≤ F a)
    (stock : ∀ g, mark R g + mark S g + mark T g =
      mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g)
    (initial : Triad v R S T i (old v B i)) (reserve : Triad v R S T ρ (v ρ h))
    (last : Triad v R S T t (value v t R))
    (buyers : ∀ a ∈ rows ρ i, Triad v R S T a (F a)) : False := by
  obtain ⟨σ,fix,pay⟩ := sold
  obtain ⟨τ,route⟩ := Quartet.route clear path
  let X := Function.update (pairBook B k j S T) i R
  have xi : X (σ i) = R := by simp [X,fix _ (show i ∉ rows ρ i by simp)]
  have xr : X ρ = {h} := by simp [X,pairBook,si.1.symm,sk.1.symm,sj.1.symm,deck.fix]
  have chain : Chains (Edge v ρ B) (rows ρ i) {k,j} σ := by
    refine chains_of_sale deck gen (by simp) ?_ fix (fun a ad => (floor a ad).trans (pay a ad))
    intro a _ na
    simp only [mem_insert,mem_singleton,not_or] at na
    exact pair_other na.1 na.2
  have still (a : I) (at' : Walk (Edge v ρ B) a t) (ai : a ≠ i) : X (σ a) = B a := by
    have ak : a ≠ k := fun e => nk (e ▸ at')
    have aj : a ≠ j := fun e => nj (e ▸ at')
    have same : σ a = a := by
      by_contra moved
      have ad : a ∈ rows ρ i := Classical.byContradiction (fun nad => moved (fix _ nad))
      obtain ⟨n,active,_,na⟩ := chain.origin ad (Or.inr moved) clear
      simp only [mem_insert,mem_singleton] at active
      rcases active with rfl|rfl
      · exact nk (na.trans at')
      · exact nj (na.trans at')
    simp [X,pairBook,same,ak,aj,ai]
  have normal (a : I) (ai : a ≠ i) :
      Triad v R S T a (value v a (X (σ a))) := by
    by_cases ar : a = ρ
    · subst a
      rw [fix _ (by simp),xr,v_one]
      exact reserve
    have ad := mem_rows.mpr ⟨ar,ai⟩
    unfold X
    rw [Function.update_of_ne (mem_rows.mp (fix.mem ad)).2]
    exact triad_mono (buyers _ ad) (pay _ ad)
  have final_paid (a : I) : Triad v R S T a (value v a (X (σ (τ a)))) := by
    by_cases at' : a = t
    · rw [at',route.endslot,xi]
      exact last
    have next : τ a ≠ i := fun e => at' (τ.injective (e.trans route.endslot.symm))
    rcases route.loose a at' with same|edge
    · rw [same] at next ⊢
      exact normal _ next
    have nextPath : Walk (Edge v ρ B) (τ a) t := by
      by_cases fixed : τ a = a
      · rw [fixed] at edge
        exact (no_loop clear .refl edge).elim
      exact (route.along (τ a) (fun e => fixed (τ.injective e))).2
    rw [still _ nextPath next]
    have before : Triad v R S T a (old v B a) := by
      by_cases ai : a = i
      · subst a; exact initial
      simpa only [old,still a (.head edge nextPath) ai] using normal a ai
    exact triad_mono before edge.2.2.le
  apply no
  refine finish v ((X ∘ σ) ∘ τ) ?_ ?_
  · intro g
    rw [count_perm,count_perm]
    have a := count_up B k S g
    have b := count_up (Function.update B k S) j T g
    have e := count_up (pairBook B k j S T) i R g
    rw [Function.update_of_ne kj.symm] at b
    rw [pair_other ik ij] at e
    change count X g + _ = _ at e
    change count (pairBook B k j S T) g + _ = _ at b
    have := deck.stock g
    have := stock g
    omega
  intro a w g hg
  simp only [Function.comp_apply] at hg ⊢
  have cp := final_paid a
  generalize σ (τ w) = n at hg ⊢
  by_cases ni : n = i
  · simp only [ni,X,Function.update_self] at hg ⊢
    exact cp.1 _ hg
  by_cases nk' : n = k
  · rw [show X n = S by simp [X,nk',ik.symm,kj]] at hg ⊢
    exact cp.2.1 _ hg
  by_cases nj' : n = j
  · rw [show X n = T by simp [X,nj',ij.symm]] at hg ⊢
    exact cp.2.2 _ hg
  by_cases nr : n = ρ
  · rw [nr,xr] at hg ⊢
    exact Face.one (aggregate nn _ _) _ g hg
  have outside : n ∉ chargedRows C B := by
    rw [three_charged_rows deck hc si sk sj ik ij kj]
    simp [ni,nk',nj',nr]
  obtain ⟨q,_,nq⟩ := (deck.reserve hc).bare n outside
  rw [show X n = {q} by simp [X,pairBook,ni,nk',nj',nq]] at hg ⊢
  exact Face.one (aggregate nn _ _) _ g hg

end EFXNPlusFive.Homogeneous.Broad
