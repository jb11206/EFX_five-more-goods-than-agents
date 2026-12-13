import EFXNPlusFive.CommonTopPose
import EFXNPlusFive.CommonTopSuffix

/-! The one-vacancy obstruction [998], first step. We avoid an abstract
Hall comparison by physically pairing the two old paths or replacing
one path by the stationary T holder. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A : I → Finset G} {C P H E : Finset G} {rank : I → ℕ}
  {h u g a q r s : G} {p t m i j e k : I} {σ τ : Equiv.Perm I}

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem best_receipt (nn : ∀ i x, 0 ≤ v i x) (P H E : Finset G) (i : I) :
    Buys v P H E i (value v i P) ∨ Buys v P H E i (value v i H) ∨
      Buys v P H E i (value v i E) := by
  rcases le_total (value v i P) (value v i H) with ph|hp
  · rcases le_total (value v i H) (value v i E) with he|eh
    · exact Or.inr (Or.inr ⟨heads_of_ge nn (ph.trans he),heads_of_ge nn he,self_heads nn i _⟩)
    exact Or.inr (Or.inl ⟨heads_of_ge nn ph,self_heads nn i _,heads_of_ge nn eh⟩)
  rcases le_total (value v i P) (value v i E) with pe|ep
  · exact Or.inr (Or.inr ⟨heads_of_ge nn pe,heads_of_ge nn (hp.trans pe),self_heads nn i _⟩)
  exact Or.inl ⟨self_heads nn i _,heads_of_ge nn hp,heads_of_ge nn ep⟩

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem cross_guard (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hq : q ∈ O t) (k : I) :
    Buys v (insert g ((O t).erase q)) {h,q} (insert u (O p)) k (value v k (O k)) :=
  ⟨L.alternate_guard (L.first_cut mixed).2.2 hq k,
    pair_heads L.trial.nn (L.paid.paid k h L.highest.label)
      (L.paid.paid k q ((L.paid.active t (by simp)).2 hq)),
    pad_heads L.trial.nn L.pair (L.psource k) (mixed k)⟩

theorem cross_spare (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hq : q ∈ O t) (order : Order p m k e) :
    Buys v (insert g ((O t).erase q)) {h,q} (insert u (O p)) e
      (value v e (insert u (O p))) := by
  rcases order with ⟨_,em⟩|⟨_,ep⟩
  · rw [em];exact L.head_at_m mixed hq
  rw [ep];exact (L.cross_guard mixed hq p).mono (mono_value L.trial.nn p (subset_insert _ _))

/-- An exposed D and an exposed X need not be simultaneously available
to force the price of E at T. One path suffices for each alternative. -/
theorem cross_t_price (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hq : q ∈ O t) (ni : ¬ Home v O t i) (nj : ¬ Home v O t j)
    (di : Buys v (insert g ((O t).erase q)) {h,q} (insert u (O p)) i
      (value v i (insert g ((O t).erase q))))
    (xj : Buys v (insert g ((O t).erase q)) {h,q} (insert u (O p)) j (value v j {h,q})) :
    Buys v (insert g ((O t).erase q)) {h,q} (insert u (O p)) t
      (value v t (insert u (O p))) := by
  have old := L.cross_guard mixed hq
  have part := crossed L.pad_parts hq L.hg
  rcases best_receipt L.trial.nn (insert g ((O t).erase q)) {h,q} (insert u (O p)) t
    with td|tx|te
  · obtain ⟨k,e,ρ,o,rt,fixe⟩ := L.suffix nj
    exact (L.trial.no (duet L.trial.nn (o.paid L.paid) part.swap (fun l => (old l).swap)
      L.trial.clear rt (stationary _ t) nj fixe rfl xj.swap td.swap
      (L.cross_spare mixed hq o).swap)).elim
  · obtain ⟨k,e,ρ,o,rt,fixe⟩ := L.suffix ni
    exact (L.trial.no (duet L.trial.nn (o.paid L.paid) part old L.trial.clear
      rt (stationary _ t) ni fixe rfl di tx (L.cross_spare mixed hq o))).elim
  exact te

/-- If a strict alternate has a p-only buyer, no old m path can
end at a buyer of the corresponding complementary pair. -/
theorem no_m_cross (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hq : q ∈ O t) (bid : value v i (O i) < value v i (insert g ((O t).erase q)))
    (off : ¬ Walk (Arrow v O) m i) (mj : Walk (Arrow v O) m j)
    (high : value v j (O j) < value v j {h,q}) : False := by
  obtain ⟨ni,orig,_⟩ := L.alternate_prices mixed hq bid
  obtain ⟨π,first⟩ := route L.trial.clear (orig.resolve_right off)
  obtain ⟨ρ,second⟩ := route L.trial.clear mj
  obtain ⟨pt,pm,tm⟩ := distinct L.paid
  have ft : π t = t := by
    by_contra n
    exact ni (first.along t n).2
  have fm : π m = m := by
    by_contra n
    exact off (first.along m n).2
  have gt : ρ t = t := by
    by_contra n
    exact tm.symm (L.tsource.no_entry (second.along t n).1)
  have gp : ρ p = p := by
    by_contra n
    exact pm.symm (L.psource.no_entry (second.along p n).1)
  have old := L.cross_guard mixed hq
  have part := crossed L.pad_parts hq L.hg
  have di := (old i).mono bid.le
  have xj := (old j).mono high.le
  apply L.trial.no
  rcases best_receipt L.trial.nn (insert g ((O t).erase q)) {h,q} (insert u (O p)) t
    with td|tx|te
  · have U : PaidThree v C {t,m,p} O := by
      rw [show ({t,m,p} : Finset I) = {p,t,m} by ext; simp only [mem_insert,mem_singleton];tauto]
      exact L.paid
    exact duet L.trial.nn U part old L.trial.clear (stationary _ t) second
      (fun mt => tm.symm (L.tsource.no_entry mt)) rfl gp td xj
      ((old p).mono (mono_value L.trial.nn p (subset_insert _ _)))
  · exact duet L.trial.nn L.paid part old L.trial.clear first (stationary _ t) ni fm rfl
      di tx (L.head_at_m mixed hq)
  have U : PaidThree v C {p,m,t} O := by
    rw [show ({p,m,t} : Finset I) = {p,t,m} by ext; simp only [mem_insert,mem_singleton];tauto]
    exact L.paid
  exact duet L.trial.nn U part old L.trial.clear first second off ft gt di xj te

end TwoLow
#print axioms TwoLow.no_m_cross
#print axioms TwoLow.cross_t_price
end
end EFXNPlusFive.CommonTopMenu
