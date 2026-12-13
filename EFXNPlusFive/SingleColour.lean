import EFXNPlusFive.SingleMenu
import EFXNPlusFive.ExchangeMarket
import EFXNPlusFive.HighStationary

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous.Single
open Finset Quartet ProtectedStop Exchange
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}

variable {D L : Finset I} {F H : I → ℝ}
  {U V A : I → Finset G} {S Z : Finset G} {σ : Equiv.Perm I}
  {α β : ℝ}

variable {ok : Finset G → Finset G → Prop}

/-- Test from any genuine two-article play that agrees with the chosen
maximum on its entire first coordinate, not only from the maximum itself. -/
theorem first_test (mkt : Exchange.Market v D L B k j ok U)
    (shown : Shown D (pairBook B k j P Q) V)
    (pay : Pays v D (old v B) V) (eq : ∀ a ∈ L, V a = U a)
    (pq : Licence v D B k j ok P Q) (tq : Licence v D B k j ok T Q)
    (pt : Licence v D B k j ok P T) (bl : Blocked v D B k j P Q T)
    (a : I) (al : a ∈ L) : value v a T ≤ value v a (U a) := by
  by_contra! win
  have gain : Higher v D L U (Function.update V a T) := by
    refine first_priority al ?_ (by simpa using win)
    intro r rl
    by_cases ar : r = a
    · subst r; simpa using win.le
    rw [Function.update_of_ne ar,eq _ rl]
  rw [← eq _ al] at win
  obtain ⟨σ,fix,chosen⟩ := shown
  have paid := pay.switch win
  have new := display_switch fix chosen T a
  by_cases ak : σ a = k
  · rw [ak] at new
    exact mkt.max.2 _ (tq.play paid (replace_k new mkt.kj)) gain
  by_cases aj : σ a = j
  · rw [aj] at new
    exact mkt.max.2 _ (pt.play paid (replace_j new)) gain
  exact mkt.no_overload pq tq pt bl ⟨paid,σ a,fix.mem (mkt.sub al),ak,aj,new⟩ gain


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem other_colour (op : Contest v ρ i k j B c d u b x y f z U)
    (shown : AtTable ρ i k j B U {x,b,z} {u,d}) :
    ∃ V, AtTable ρ i k j B V {x,b,z} {u,c} ∧ Pays v (rows ρ i) (old v B) V ∧
      ∀ a ∈ zone v ρ B k (rows ρ i), V a = U a := by
  let D := rows ρ i
  let L := zone v ρ B k D
  let A := pairBook B k j {x,b,z} {u,d}
  let Z := pairBook B k j {x,b,z} {u,c}
  have jl : j ∉ L := fun mem => s.kj (source_only s.srcJ.2.1 (mem_zone.mp mem).2)
  have kl : k ∈ L := mem_zone.mpr ⟨s.kd,.refl⟩
  have lone : Lone v ρ i B k A := by
    intro a _ ak
    by_cases aj : a = j
    · rw [aj]; unfold A; rw [pair_at_j]
      exact Or.inr ⟨s.novelP,s.onlyP.ban s.srcK s.kj⟩
    exact Or.inl (pair_other ak aj)
  obtain ⟨σ,fix,chosen⟩ := shown
  have pay (a : I) (ad : a ∈ D) : old v B a ≤ value v a (A (σ a)) := by
    rw [show A (σ a) = U a from (chosen _).symm]
    exact op.paid _ ad
  have maps := (s.zone_locked s.kd lone fix pay).1
  have agree (a : I) (al : a ∈ L) : Z a = A a := by
    have aj : a ≠ j := fun e => jl (e ▸ al)
    simp [Z,A,pairBook,aj]
  have other : Sold v (D \ L) (old v B) Z := by
    obtain ⟨t,dem,jt⟩ := s.flip.viaP
    refine route_sale s.clear jt ?_ (by unfold Z; rw [pair_at_j]; exact dem.2.le) ?_
    · intro a ja at'
      exact mem_sdiff.mpr ⟨s.j_rows ja,fun al =>
        s.flip.onlyP.miss s.srcK s.kj dem ((mem_zone.mp al).2.trans at')⟩
    · intro a ha aj
      exact pair_other (fun eq => (mem_sdiff.mp ha).2 (eq.symm ▸ kl)) aj
  obtain ⟨τ,fix',pay',pres⟩ := stitch fix pay (zone_sub _ _ _ _ _) maps agree other
  refine ⟨Z ∘ τ,⟨τ,fix',fun _ => rfl⟩,pay',?_⟩
  exact fun a al => (pres a al).trans (chosen _).symm

theorem SP_other (op : Contest v ρ i k j B c d u b x y f z U)
    (shown : AtTable ρ i k j B U {x,b,z} {u,d}) :
    Tested v ρ i U {f,d} := by
  obtain ⟨V,table,pay,eq⟩ := s.other_colour op shown
  intro a ad
  by_contra! gt
  have path := s.flip.onlyK.path s.clear
    (show Demand v ρ B {f,d} a from ⟨(mem_rows.mp ad).1,lt_of_le_of_lt (op.paid _ ad) gt⟩)
  exact gt.not_ge (first_test (opposite op) table pay eq (fun _ => Menu.left .SP)
    (fun _ => (Menu.left .PK).swap) (fun _ => Menu.left .SK) s.flip.SPK a
    (mem_zone.mpr ⟨ad,path⟩))

end Arena
end
#print axioms Arena.SP_other
end EFXNPlusFive.Homogeneous.Single
