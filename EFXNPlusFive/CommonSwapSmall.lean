import EFXNPlusFive.CommonSwapPath

/-!
# The two small u-pairs are always bought at the original t [1547]

For the more valuable pair, the source of the pre-existing t-only
claimant is either a real retained singleton or t. The latter route
releases precisely that pair; the departing t now still buys both
small u-pairs by the orientation. No former triple is counted twice.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

namespace SwapTable
variable (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
include s

theorem t_direct (bill : NonCentral v O p t x u)
    (rack : Rack v (fun i => v i h) {b,g,x} p m (insert w (insert z {h,a})) V)
    (ft : V t = {u,y}) (gain : ∀ i, Other p m i → value v i (O i) ≤ value v i (V i))
    (want : value v t (O t) ≤ value v t {u,y})
    (dear : value v t {u,w} ≤ value v t {u,y})
    (path : SwapPath v V p m t i σ {h,a}) : False := by
  have nn := s.trial.nn
  have lifted := rack.deliver (F' := insert z {u,y,w}) path.src path.grant
    (by intro q;rw [ft];simp only [mem_insert,mem_singleton];tauto)
    (by
      intro q hq
      rcases mem_insert.mp hq with e'|e'
      · rw [e'];simp [(s.zn s.highest.label).symm,s.toTwoLow.hu,s.hy,s.rev.hy]
      rw [mem_singleton.mp e'];simp [(s.zn s.ac).symm,s.ua.symm,s.ay,s.rev.ay])
    (.inr (.inr ⟨h,a,rfl,fun _ => le_rfl,fun j => s.highest.best j _ s.ac⟩))
  have ph : v p h ≤ value v p {u,y,w} :=
    (atom_le nn p (show h ∈ ({h,a} : Finset G) by simp)).trans (s.unshifted bill want).le
  apply s.trial.no
  refine lifted.finish nn {u,y,w} {z}
    (by intro q; simp only [mem_insert,mem_singleton];tauto)
    (by intro q hq hz;rw [mem_singleton.mp hz] at hq; simp [s.zn s.uc,s.zn s.yc,s.zn s.wc] at hq)
    ⟨ph, Heads.raise s.cheap ph⟩ (by rw [value,sum_singleton];exact s.mz)
    (bare_heads ((nn p h).trans ph)) (by rw [value,sum_singleton];exact s.at_M) ?_
  intro j hj
  refine ⟨Heads.raise ?_ (path.grant.gain j hj),bare_heads ((nn j h).trans (lifted.paid j hj).1)⟩
  by_cases jt : j = t
  · subst j
    rw [ft]
    exact s.head_N ((s.pair_old t).trans want) le_rfl dear
  exact Heads.raise (s.head_N (s.pair_old j) (bill j hj.1 jt y s.ye)
    (bill j hj.1 jt w s.we)) (gain j hj)

theorem t_block (bill : NonCentral v O p t x u)
    (ti : Home v O t i) (pi' : ¬ Home v O p i) (it : i ≠ t) (im : i ≠ m)
    (bid : value v i (O i) < value v i {a,g})
    (want : value v t (O t) ≤ value v t {u,y})
    (dear : value v t {u,w} ≤ value v t {u,y}) : False := by
  obtain ⟨V,rack,ft,old,gain⟩ := s.fpost want
  obtain ⟨r,σ,path,hr⟩ := s.t_supplier bill ft old gain ti pi' it im bid
  rcases hr with rfl|⟨q,hq⟩
  · exact s.t_direct bill rack ft gain want dear path
  have paid (j : I) (hj : Other p m j) : v j q ≤ value v j (V j) := by
    simpa only [hq,value,sum_singleton] using path.paid j hj
  exact s.trial.no (bare_return s.trial.nn rack path.src hq
    (by simp [(s.zn s.wc).symm,s.rev.hy.symm,s.rev.ay.symm])
    (by simp [s.zn s.highest.label,s.zn s.ac])
    (fun j => s.highest.best j _ s.wc) (fun j => s.highest.best j _ s.ac)
    le_rfl s.ha paid (fun j hj => (s.priv j hj.1).trans (gain j hj))
    s.cheap s.ph s.mz path.grant)

theorem t_pay (bill : NonCentral v O p t x u)
    (ti : Home v O t i) (pi' : ¬ Home v O p i) (it : i ≠ t) (im : i ≠ m)
    (bid : value v i (O i) < value v i {a,g}) :
    value v t {u,y} ≤ value v t (O t) := by
  apply le_of_not_gt
  intro want
  rcases le_total (value v t {u,w}) (value v t {u,y}) with dear|dear
  · exact s.t_block bill ti pi' it im bid want.le dear
  exact s.rev.t_block bill ti pi' it im bid (want.le.trans dear) dear

theorem paid_small (bill : NonCentral v O p t x u)
    (ti : Home v O t i) (pi' : ¬ Home v O p i) (it : i ≠ t) (im : i ≠ m)
    (bid : value v i (O i) < value v i {a,g}) :
    ∀ j, j ≠ p → ∀ f ∈ (O t).erase x, value v j {u,f} ≤ value v j (O j) := by
  intro j jp f hf
  by_cases jt : j = t
  · rw [jt]; rw [s.yz,mem_insert,mem_singleton] at hf
    rcases hf with rfl|rfl
    · exact s.t_pay bill ti pi' it im bid
    exact s.rev.t_pay bill ti pi' it im bid
  exact bill j jp jt f hf

#print axioms paid_small

end SwapTable
end EFXNPlusFive.CommonTopMenu
