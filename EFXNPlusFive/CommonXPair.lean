import EFXNPlusFive.CommonXPrice

/-! A strict b+d claim would pay for a disjoint triple at m.
The contested index d itself is ruled out with the original dual paths;
the actual omitted atom then gives the requisite high-pair test. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


namespace BPort
variable (S : BPort v C rank O p t m h u g)
include S

theorem first_alternate (hb : b ∈ O p) (hz : z ∈ O t)
    (tk : Home v O t k) (ask : value v k (O k) < value v k {b,z}) :
    Whole v O (Alt O t g z) := by
  intro l
  apply le_of_not_gt
  intro bid
  have off : ¬ Home v O t l := fun tl => (S.alternate_shut S.paid_g hz l tl).not_gt bid
  have origin := (S.origins l).resolve_right (fun r => r.elim off (fun ml => off (S.inside.trans ml)))
  have bz : b ≠ z := fun eq => (distinct S.paid).1 (S.paid.unique _ _ z (eq ▸ hb) hz)
  have pair := insert_subset (S.pcore hb) (singleton_subset_iff.mpr (S.tcore hz))
  have parts := S.alternate_parts hz
  have dis : Disjoint (Alt O t g z) {b,z} := by
    apply disjoint_left.mpr
    intro q eq mem
    rcases mem_insert.mp mem with e|e
    · exact parts.ph q (e.symm ▸ hb) eq
    exact parts.th q (by simp [mem_singleton.mp e]) eq
  apply S.trial.no_dual (r:=p) (t:=t) (by simp) (by simp) (distinct S.paid).1
    parts.core_right pair (by rw [S.three hz];decide) (card_pair bz).ge dis _
    (S.alternate_guard S.paid_g hz) (S.pair_guarded (S.pcore hb) (S.tcore hz))
    origin tk off bid ask.le
  intro q hq
  rcases mem_union.mp hq with old|old
  · rcases mem_insert.mp old with eq|mem
    · exact .inr (.inr (eq.symm ▸ S.toTwoLow.spare.free))
    exact .inr (.inl (mem_erase.mp mem).2)
  rcases mem_insert.mp old with eq|eq
  · exact .inl (eq.symm ▸ hb)
  exact .inr (.inl ((mem_singleton.mp eq).symm ▸ hz))

end BPort

theorem TwoLow.x_pair_prices (L : TwoLow v C rank O p t m h u g)
    (inside : Home v O t m) (mix : HomeMixed v O p t u)
    (paid_g : ∀ l q, q ∈ O t → value v l {q,g} ≤ value v l (O l))
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (off : ¬ Home v O t i) (bid : value v i (O i) < value v i {a,u})
    (jz : TOnly v O p t m j) (want : value v j (O j) < value v j {a,g})
    (fail : ¬ Heads v m (insert g (O t)) (v m x))
    (push : ∀ d ∈ O t, ∀ k, TOnly v O p t m k → value v k (O k) < value v k {b,d} →
      ∀ z ∈ O t, z ≠ d → value v m {h,z} ≤ v m x) :
    ∀ l d, d ∈ O t → value v l {b,d} ≤ value v l (O l) := by
  have gate : BPort v C rank O p t m h u g :=
    ⟨L,inside,mix,paid_g,fun _ hz _ buy _ tk => L.alt_low paid_g hz buy tk⟩
  intro l d hd
  apply le_of_not_gt
  intro ask
  have bd : b ≠ d := fun eq => (distinct L.paid).1 (L.paid.unique _ _ d (eq ▸ hb) hd)
  have sub : ({b,d} : Finset G) ⊆ insert b (O t) :=
    insert_subset_insert b (singleton_subset_iff.mpr hd)
  have narrow := L.exterior_t_only ha hb ab off bid jz want sub (card_pair bd).ge
    (L.pair_guarded (gate.pcore hb) (gate.tcore hd)) ask
  obtain ⟨z,hz,k,dispute⟩ := L.alternate_buyer
  have zd : z ≠ d := by
    rintro rfl
    exact (gate.first_alternate hb hd narrow.1 ask k).not_gt dispute
  obtain ⟨_,bill⟩ := gate.owns hz dispute (push d hd l narrow ask z hz zd)
  exact fail (Heads.raise (self_heads L.trial.nn _ _) bill)

theorem TwoLow.nonguard (L : TwoLow v C rank O p t m h u g)
    (outer : ¬ TOnly v O p t m i) :
    Heads v i (insert g (O p)) (value v i (O i)) := by
  by_cases pi : Home v O p i
  · exact L.p_terminal pi
  have mi : Home v O m i := by
    by_contra none
    exact outer ⟨((L.origins i).resolve_left pi).resolve_right none,pi,none⟩
  exact pad_heads L.trial.nn L.pair (L.psource i)
    fun _ hc => L.m_cone_g_pair ((L.paid.active p (by simp)).2 hc) mi

theorem TwoLow.raised_terminal (L : TwoLow v C rank O p t m h u g)
    {w : ℝ} (old : value v i (O i) ≤ w) (lift : value v i {h,g} ≤ w) :
    Heads v i (insert g (O p)) w :=
  old_pad L.trial.nn L.pair ((L.psource i).trans old)
    (fun c hc => L.highest.best i c ((L.paid.active p (by simp)).2 hc)) L.hg lift

#print axioms TwoLow.x_pair_prices
#print axioms TwoLow.nonguard
#print axioms TwoLow.raised_terminal
end
end EFXNPlusFive.CommonTopMenu

