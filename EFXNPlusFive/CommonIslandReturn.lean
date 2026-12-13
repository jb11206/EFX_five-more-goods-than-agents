import EFXNPlusFive.CommonIsland

/-! The two releases in [1013] really place the disputed triple,
its complementary pair and the remaining triple. We retain only
the old receipt bound on bare slots, so no matching-class theorem
or genericity assumption is needed. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A : I → Finset G} {C P H E : Finset G} {rank : I → ℕ}
  {h u g a q r s : G} {p t m i j e k : I} {σ τ : Equiv.Perm I}
  {d e' x y z δ ε : I} {K X Y F : Finset I} {R : I → Prop} {B V : I → Finset G}

namespace Island
variable (S : Island v O A t δ ε K X)
include S

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem left_out (hi : i ∈ K) : ¬ Home v O t i := (S.covers i).mpr (.inl hi)

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem right_out (hi : i ∈ X) : ¬ Home v O t i := (S.covers i).mpr (.inr hi)

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem together (hi : i ∈ K) (hj : j ∈ X) :
    ∃ ρ : Equiv.Perm I, ρ i = δ ∧ ρ j = ε ∧ ρ t = t ∧
      ∀ l, l ≠ i → l ≠ j → value v l (O l) ≤ value v l (A (ρ l)) := by
  obtain ⟨μ,mi,paym,fixm⟩ := S.left i hi
  obtain ⟨ν,nj,payn,fixn⟩ := S.right j hj
  have avoid {z : I} (hz : z ∈ K) : z ∉ X := disjoint_left.mp S.apart hz
  have outside : j ∉ K := fun h' => avoid h' hj
  have tk : t ∉ K := fun h' => S.left_out h' .refl
  have tx : t ∉ X := fun h' => S.right_out h' .refl
  refine ⟨μ.trans ν,by simp [mi,fixn _ (avoid S.first)],by simp [fixm _ outside,nj],
    by simp [fixm _ tk,fixn _ tx],?_⟩
  intro l li lj
  change value v l (O l) ≤ value v l (A (ν (μ l)))
  by_cases lk : l ∈ K
  · have ml : μ l ∈ K := by
      by_contra h'
      exact h' (by rw [μ.injective (fixm _ h')];exact lk)
    rw [fixn _ (avoid ml)]
    exact paym l li
  rw [fixm l lk]
  exact payn l lj

omit [Fintype I] in
theorem finish {Q W : Finset G} (nn : ∀ i z, 0 ≤ v i z) (U : PaidThree v C {p,t,m} O)
    (D : Pose v O p t m P H A σ) (ord : Order p m (σ δ) (σ ε))
    (parts : Parts C Q W E) (old : ∀ i, Buys v Q W E i (value v i (O i)))
    (hi : i ∈ K) (hj : j ∈ X)
    (pi : Buys v Q W E i (value v i Q)) (pj : Buys v Q W E j (value v j W))
    (pt : Buys v Q W E t (value v t E)) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  obtain ⟨ρ,ri,rj,rt,earn⟩ := S.together hi hj
  have u' : PaidThree v C {σ δ,σ ε,t} O := by
    rw [show ({σ δ,σ ε,t} : Finset I) = {σ δ,t,σ ε} by
      ext; simp only [mem_insert,mem_singleton];tauto]
    exact ord.paid U
  obtain ⟨de,dt,et⟩ := distinct u'
  let η := ρ.trans σ
  have li : η i = σ δ := by simp [η,ri]
  have lj : η j = σ ε := by simp [η,rj]
  have lt : η t = t := by simp [η,rt,D.frozen.hole]
  apply board_finish nn u' parts η
  intro l
  by_cases ie : l = i
  · subst l;simpa [board,li] using pi
  by_cases je : l = j
  · subst l;simpa [board,lj,de.symm] using pj
  by_cases te : l = t
  · subst l;simpa [board,lt,dt.symm,et.symm] using pt
  have nd : η l ≠ σ δ := fun f => ie (η.injective (f.trans li.symm))
  have ne : η l ≠ σ ε := fun f => je (η.injective (f.trans lj.symm))
  have nt : η l ≠ t := fun f => te (η.injective (f.trans lt.symm))
  have side := ord.other (i := ρ l) (fun f => nd (congrArg σ f))
    (fun f => ne (congrArg σ f))
  simp only [board,ite_eq_right nd,ite_eq_right ne,ite_eq_right nt]
  exact (old l).mono (by simpa only [D.aside side.1 side.2,η,Equiv.trans_apply] using earn l ie je)

end Island

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

/-- D and X cannot be supported in separate released regions, in
either order. This includes equality with the old whole receipt. -/
theorem island_cross (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (D : Pose v O p t m P H A σ) (ord : Order p m (σ δ) (σ ε))
    (S : Island v O A t δ ε K X) (hq : q ∈ O t) (hi : i ∈ K) (hj : j ∈ X)
    (cross : (value v i (O i) ≤ value v i (insert g ((O t).erase q)) ∧
                value v j (O j) ≤ value v j {h,q}) ∨
             (value v i (O i) ≤ value v i {h,q} ∧
                value v j (O j) ≤ value v j (insert g ((O t).erase q)))) : False := by
  have old := L.cross_guard mixed hq
  have parts := crossed L.pad_parts hq L.hg
  apply L.trial.no
  rcases cross with ⟨di,xj⟩|⟨xi,dj⟩
  · have ti := (old i).mono di
    have tj := (old j).mono xj
    exact S.finish L.trial.nn L.paid D ord parts old hi hj ti tj
      (L.cross_t_price mixed hq (S.left_out hi) (S.right_out hj) ti tj)
  have ti := (old i).mono xi
  have tj := (old j).mono dj
  exact S.finish L.trial.nn L.paid D ord parts.swap (fun l => (old l).swap) hi hj
    ti.swap tj.swap (L.cross_t_price mixed hq (S.right_out hj) (S.left_out hi) tj ti).swap

/-- Once a first-run holder supports the q pair, all original
strict D_q buyers lie on that side. If such a buyer exists then
other outside-T supporters of the pair do too. -/
theorem island_confine (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (D : Pose v O p t m P H A σ) (ord : Order p m (σ δ) (σ ε))
    (S : Island v O A t δ ε K X) (hq : q ∈ O t)
    (support : value v δ (O δ) ≤ value v δ {h,q})
    (bid : ∃ j, value v j (O j) < value v j (insert g ((O t).erase q))) :
    (∀ i, value v i (O i) < value v i (insert g ((O t).erase q)) → i ∈ K) ∧
    (∀ i, ¬ Home v O t i → value v i (O i) ≤ value v i {h,q} → i ∈ K) := by
  have first (i : I) (b : value v i (O i) < value v i (insert g ((O t).erase q))) :
      i ∈ K := by
    refine ((S.covers i).mp (L.alternate_prices mixed hq b).1).resolve_right ?_
    intro ix
    exact L.island_cross mixed D ord S hq S.first ix (.inr ⟨support,b.le⟩)
  refine ⟨first,?_⟩
  obtain ⟨k,b⟩ := bid
  intro i o x
  refine ((S.covers i).mp o).resolve_right ?_
  intro ix
  exact L.island_cross mixed D ord S hq (first k b) ix (.inl ⟨b.le,x⟩)

end TwoLow
#print axioms TwoLow.island_confine
end
end EFXNPlusFive.CommonTopMenu
