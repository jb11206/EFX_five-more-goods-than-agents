import EFXNPlusFive.CommonDepositChain

/-! A funded edge need only be weak at the current price. Every
changed row still gains strictly at its *original* price; therefore
the usual selected comparison and the literal labels survive ties. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

/-- True original edge, also affordable after the current change. -/
def RetainEdge (v : I → G → ℝ) (O A : I → Finset G) (i j : I) : Prop :=
  Arrow v O i j ∧ value v i (A i) ≤ value v i (O j)

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem walk_back (path : Walk (RetainEdge v O A) i j) : Home v O i j :=
  Relation.ReflTransGen.mono (fun _ _ e => e.1) _ _ path

namespace Deposit
variable (N : Deposit v C rank O p t m h u g c e k z w A σ)
include N

theorem extend {P : Finset G} 
    (slots : Fixed v O t τ)
    (up : Rise v A (seated O p P τ)) (strict : Advance v O (seated O p P τ))
    (exactp : seated O p P τ p = {w}) :
    ∃ B ρ, Pose v O p t m P (O m) B ρ ∧ B p = {w} ∧ Rise v A B := by
  let D := seated O p P τ
  have old : Rise v O D := strict.rise
  obtain ⟨ρ,safe,clear⟩ := settle v O t D
  have fp : ρ p = p := by
    let j := ρ.symm p
    have jp : ρ j = p := ρ.apply_symm_apply p
    have eq : j = p := by
      by_contra neq
      have strict' := (safe.2 j).resolve_left (fun e' => neq (e'.symm.trans jp))
      have want : value v j (D j) < value v j (D (ρ j)) := strict'
      rw [jp,show D p = {w} from exactp,show value v j {w} = v j w by simp [value]] at want
      exact want.not_ge ((N.quiet j neq).trans (old j))
    exact eq ▸ jp
  have mount : D = board O p t m P (O t) (O m) ∘ τ := by
    funext i
    simp only [D,seated,swapIn,Function.comp_apply,board]
    split_ifs <;> simp_all only
  refine ⟨D ∘ ρ,ρ.trans τ,⟨?_,safe.1.trans slots,?_,strict.trans safe.more,clear⟩,
    by rw [Function.comp_apply,fp];exact exactp,up.trans safe.rise⟩
  · rw [mount];rfl
  intro i ti
  have ip : i ≠ p := fun e' => N.outside (e' ▸ ti)
  simp [D,seated,swapIn,safe.1 _ ti,slots _ ti,ip]

theorem append (slot : σ i = p) (xt : x ∈ O t) (path : Walk (RetainEdge v O A) i j)
    (bid : value v j (O j) < value v j (Alt O t g x))
    (pay : value v j (A j) ≤ value v j (Alt O t g x)) :
    ∃ B τ, Deposit v C rank O p t m h u g c e k x w B τ ∧ Rise v A B := by
  have out : ¬ Home v O t j := fun tj => (N.alt_home xt j tj).not_gt bid
  have clear : Clear (RetainEdge v O A) := by
    intro K ne
    obtain ⟨s,hs,src⟩ := N.trial.clear K ne
    exact ⟨s,hs,fun d hd ed => src _ hd ed.1⟩
  obtain ⟨ρ,rt⟩ := route clear path
  have fixed : Fixed v O t ρ := by
    intro d td
    by_contra moved
    exact out (td.trans (walk_back (rt.along d moved).2))
  have fp : ρ p = p := by
    by_contra moved
    exact (N.out slot).1 (N.psource.no_entry (walk_back (rt.along p moved).1))
  let τ := ρ.trans σ
  let P := Alt O t g x
  let B := seated O p P τ
  have jp : τ j = p := (congrArg σ rt.endslot).trans slot
  have keep (d) (dj : d ≠ j) : B d = A (ρ d) := by
    have off : τ d ≠ p := fun eq => dj (τ.injective (eq.trans jp.symm))
    exact (seated_off off).trans ((seated_off (T:=Alt O t g z)
      (show σ (ρ d) ≠ p from off)).symm.trans (congrFun N.pose.seated_eq _).symm)
  have both (d) : value v d (A d) ≤ value v d (B d) ∧
      (B d = O d ∨ value v d (O d) < value v d (B d)) := by
    by_cases dj : d = j
    · rw [dj,show B j = P from seated_at jp]
      exact ⟨pay,.inr bid⟩
    rw [keep d dj]
    by_cases eq : ρ d = d
    · rw [eq]; exact ⟨le_rfl,N.pose.more d⟩
    have next : ρ d ≠ i := fun e' => dj (ρ.injective (e'.trans rt.endslot.symm))
    have reach := (walk_back (rt.along d eq).1).tail ((rt.loose d dj).resolve_left eq).1
    rw [N.stationary (N.after slot reach next)]
    have edge := (rt.loose d dj).resolve_left eq
    exact ⟨edge.2,.inr edge.1⟩
  have exactp : B p = {w} := by
    have np : τ p ≠ p := by simpa [τ,fp] using N.active
    exact (seated_off np).trans (by simpa only [τ,Equiv.trans_apply,fp] using N.original)
  obtain ⟨U,π,place,hold,gain⟩ := N.extend (P:=P)
    (fixed.trans N.pose.frozen) (fun d => (both d).1) (fun d => (both d).2) exactp
  exact ⟨U,π,⟨N.toFork,xt,place,hold,N.wc,N.quiet⟩,gain⟩

end Deposit
#print axioms Deposit.append
end
end EFXNPlusFive.CommonTopMenu
