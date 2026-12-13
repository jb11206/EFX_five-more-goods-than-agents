import EFXNPlusFive.CommonInnerBareExit
import EFXNPlusFive.CommonHighReturn

/-! The two original mixed prices are only assumed paid in the old
t cone. If an x+g head is unpaid, the common-h first cut gives a real
mixed buyer outside that cone. The buyer is genuinely on a p path
to m, by the actual comparison with M=h+u. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G}
  {p t m i : I} {rank : I → ℕ} {h u g x : G}

def HomeMixed (v : I → G → ℝ) (O : I → Finset G) (p t : I) (u : G) : Prop :=
  ∀ j, Home v O t j → ∀ c ∈ O p, value v j {c,u} ≤ value v j (O j)

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem mixed_exterior (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (guard : HomeMixed v O p t u) :
    ∃ j c, c ∈ O p ∧ ¬ Home v O t j ∧ Home v O p j ∧
      value v j (O j) < value v j {c,u} ∧ Home v O p m := by
  have bad : ¬ (∀ j c, c ∈ O p → value v j {c,u} ≤ value v j (O j)) :=
    fun paid => (not_lt_of_ge ((s.first_cut paid).2.2 i x hx)) bid
  push Not at bad
  obtain ⟨j,c,cp,big⟩ := bad
  have out : ¬ Home v O t j := fun hi => (not_lt_of_ge (guard j hi c cp)) big
  obtain ⟨_,_,path⟩ := s.mixed_buyer cp big
  have hp : Home v O p j := path.resolve_right out
  have xc := (s.paid.active p (by simp)).2 cp
  have arrow : Arrow v O j m := by
    unfold Arrow
    rw [s.topPair]
    exact big.trans_le (major_pair s.trial.nn s.hu (s.highest.best j c xc))
  exact ⟨j,c,cp,out,hp,big,hp.tail arrow⟩

/-- A genuine exterior bare source supplies the paid-home mixed bank
used in [1459]. All four exclusions of h and u follow from the actual
retained physical pair, rather than being additional hypotheses. -/
theorem bare_home_mixed {P Q : Finset G} {A W : I → Finset G}
    {σ : Equiv.Perm I} {s0 : I} {z pad : G}
    (hm : Home v O t m)
    (pose : Pose v O p t m P (O m) A σ)
    (stock : Stock C P Q (O m) pad) (src : OuterSource v O t A s0)
    (zc : z ∉ C) (old : A s0 = {z}) (step : Slide v O t A W s0 Q)
    (payP : Early.Guarded v A P) (payQ : Early.Guarded v A Q)
    (hist : Early.Guarded v O P ∨ ∃ V, Prior v C P h O t V) :
    HomeMixed v O p t u := by
  let setup : Setup v C rank O p t m h := ⟨s.trial,s.highest,hm,
    by rw [s.topPair,card_pair s.hu]⟩
  have pout : ¬ Home v O t p := fun path =>
    (distinct s.paid).1 (s.psource.no_entry path).symm
  have hh : h ∈ O m := s.at_m
  have uu : u ∈ O m := by rw [s.topPair]; simp
  have hc : u ∈ C := (s.paid.active m (by simp)).2 uu
  intro i hi c cp
  have cc : c ∈ C := (s.paid.active p (by simp)).2 cp
  have distinctPM := (distinct s.paid).2.1
  have cu : c ≠ u := fun eq => distinctPM (s.paid.unique p m c cp (eq.symm ▸ uu))
  have ch : h ≠ c := fun eq => distinctPM (s.paid.unique p m c cp (eq ▸ hh))
  have hp : h ∉ P := fun yes => stock.patch.ph h yes hh
  have hq : h ∉ Q := fun yes => stock.patch.th h yes hh
  have up : u ∉ P := fun yes => stock.patch.ph u yes uu
  have uq : u ∉ Q := fun yes => stock.patch.th u yes uu
  have below := setup.bare_mixed_checked pose stock pout src zc old step payP payQ hist
    cc hc cu ch s.hu hp hq up uq hi
  exact below.le.trans (s.paid.paid i h s.highest.label)

theorem mixed_low_inside (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (guard : HomeMixed v O p t u) :
    (∀ k, Home v O p k → value v k (O t) < v k h) ∧ value v m (O t) < v m h := by
  obtain ⟨j,c,cp,out,_,pay,hm⟩ := s.mixed_exterior hx bid guard
  have low := s.reverse_low hx bid cp pay out
  exact ⟨low,low m hm⟩

end TwoLow
#print axioms TwoLow.mixed_exterior
#print axioms TwoLow.bare_home_mixed
#print axioms TwoLow.mixed_low_inside
end EFXNPlusFive.CommonTopMenu
