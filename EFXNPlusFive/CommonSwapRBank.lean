import EFXNPlusFive.CommonSwapPrice
import EFXNPlusFive.CommonSponsorCap

/-! Two restricted G indices fund the old R bank for the corresponding
enlarged B. The temporary private sponsor need not be the later winner. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C U : Finset G}
  {p t m i k : I} {rank : I → ℕ} {h u g a b f d : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem swapped_r_bank (hm : Home v O t m)
    (ab : O p = {a,b}) (ne : a ≠ b)
    (hk : Home v O t k) (mix : value v k (O k) < value v k {a,u})
    (oldb : ∀ w ∈ O t, Whole v O {b,w}) (bg : Whole v O {b,g})
    (pLow : value v p (insert g (O t)) ≤ v p h)
    (dt : d ∈ O t) (fd : f ∈ (O t).erase d) (bid : value v i (O i) < value v i {f,g}) :
    ∀ l, Home v O t l → Heads v l (insert b (insert g ((O t).erase d))) (value v l (O l)) := by
  classical
  let D := insert g ((O t).erase d)
  have ac : a ∈ C := (s.paid.active p (by simp)).2 (by rw [ab];simp)
  have ap : a ∈ O p := by rw [ab];simp
  have bp : b ∈ O p := by rw [ab];simp
  have bc := (s.paid.active p (by simp)).2 bp
  have dc := (s.paid.active t (by simp)).2 dt
  have ad : a ≠ d := fun e => (distinct s.paid).1 (s.paid.unique _ _ a ap (e.symm ▸ dt))
  have bad := s.inside_mixed_closed hm (mem_of_mem_erase fd) bid
  have cap := s.sponsored_cap hm
  obtain ⟨z,σ,A,zC,pose,bare,quiet⟩ := s.g_sponsor (mem_of_mem_erase fd) bid hm
  obtain ⟨mh,mbank⟩ := cap f (mem_of_mem_erase fd) ⟨i,bid⟩ z A σ pose bare zC quiet
  obtain ⟨B,τ,mount,_,guardD⟩ :=
    s.restricted_active_exit hm bad ab (oldb d dt) ab ne hk mix dt fd pose bare zC quiet pLow mh mbank
  obtain ⟨subD,dd,dm,dp,_⟩ := s.stock_for_objection dt
  have hD : ∀ l, Home v O t l → value v l D ≤ value v l (O l) :=
    fun l hl => s.r_alternates_paid hm bad ab oldb ab ne hk mix pLow cap l hl d dt
  have bn : b ∉ D := fun h => disjoint_left.mp dp h bp
  have pairJ : ({a,d} : Finset G).card = 2 := card_pair ad
  have coreJ : ({a,d} : Finset G) ⊆ C := by simp [insert_subset,ac,dc]
  have Jguard := fun l => Heads.raise (pair_guard coreJ pairJ s.paid.paid l) (mount.rise l)
  have Mguard := fun l => Heads.raise (s.paid.efx l m) (mount.rise l)
  have M2 : 2 ≤ (O m).card := (s.paid.active m (by simp)).1
  have rWhole (U : Finset G) (sub : U ⊆ D) (size : U.card = 2) (l : I) (hl : Home v O t l) :
      value v l (insert b U) ≤ value v l (O l) := by
    have payU (n : I) : value v n U ≤ value v n (B n) := by
      have gd : g ∉ (O t).erase d := fun yes => s.spare.free t (mem_of_mem_erase yes)
      have d3 : D.card = 3 := by
        change (insert g ((O t).erase d)).card = 3
        rw [card_insert_of_notMem gd,card_erase_of_mem dt,s.triple]
      have one : (D \ U).Nonempty := by
        apply card_pos.mp
        rw [card_sdiff_of_subset sub,d3,size]
        decide
      obtain ⟨x,hx⟩ := one
      have within : U ⊆ D.erase x := fun y hy => mem_erase.mpr
        ⟨fun eq => (mem_sdiff.mp hx).2 (eq ▸ hy),sub hy⟩
      exact (mono_value s.trial.nn n within).trans (guardD n x (mem_sdiff.mp hx).1)
    have bpays (n : I) (q : G) (hq : q ∈ U) : value v n {q,b} ≤ value v n (B n) := by
      rw [pair_comm q b]
      rcases mem_insert.mp (sub hq) with rfl|qt
      · exact (bg n).trans (mount.rise n)
      exact (oldb q (mem_of_mem_erase qt) n).trans (mount.rise n)
    have guard := fun n => pad_heads s.trial.nn size (payU n) (bpays n)
    have patch : Patch C {a,d} (insert b U) (O m) := by
      refine ⟨⟨pairJ.ge,coreJ⟩,⟨size.ge.trans (card_le_card (subset_insert ..)),
        insert_subset bc (sub.trans subD)⟩,⟨M2,(s.paid.active m (by simp)).2⟩,?_,?_,?_⟩
      · intro x hp hx
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl
        · rcases mem_insert.mp hx with e|hx
          · exact ne e
          exact disjoint_left.mp dp (sub hx) ap
        rcases mem_insert.mp hx with e|hx
        · exact (distinct s.paid).1 (s.paid.unique _ _ b bp (e ▸ dt))
        exact dd (sub hx)
      · intro x hp hx
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl
        · exact (distinct s.paid).2.1 (s.paid.unique _ _ _ ap hx)
        exact (distinct s.paid).2.2 (s.paid.unique _ _ _ dt hx)
      · intro x hu hx
        rcases mem_insert.mp hu with rfl|hu
        · exact (distinct s.paid).2.1 (s.paid.unique _ _ _ bp hx)
        exact disjoint_left.mp dm (sub hu) hx
    have contra := mount.forbid_home_current s.trial.toSelected patch Jguard guard Mguard l hl
    rwa [mount.home l hl] at contra
  intro l hl x hx
  by_cases xb : x = b
  · subst x
    rw [erase_insert bn]
    exact hD l hl
  have xd : x ∈ D := (mem_insert.mp hx).resolve_left xb
  have gd : g ∉ (O t).erase d := fun yes => s.spare.free t (mem_of_mem_erase yes)
  have nD : D.card = 3 := by
    change (insert g ((O t).erase d)).card = 3
    rw [card_insert_of_notMem gd,card_erase_of_mem dt,s.triple]
  rw [erase_insert_of_ne (Ne.symm xb)]
  exact rWhole (D.erase x) (erase_subset ..) (by rw [card_erase_of_mem xd,nD]) l hl

end TwoLow
#print axioms TwoLow.swapped_r_bank
end EFXNPlusFive.CommonTopMenu
