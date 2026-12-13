import EFXNPlusFive.CommonTopSoleHome
import EFXNPlusFive.CommonTOnlyBank
import EFXNPlusFive.CommonTOnlyFinish
import EFXNPlusFive.CommonBPost
import EFXNPlusFive.CommonScopedReach

/-! [1278] §1 and [1379] §5. A common selector on the original triple-only rows. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B N : I → Finset G} {Q J Y : Finset G} {q y w c d l : G} {s : I}
variable {d₀ d₁ : I} {X : Finset I}

open EFXNPlusFive.CommonReach
variable {R U V W : Finset G}

variable {K : Finset G}

def TTicket (O : I → Finset G) (t : I) (h g b : G) (J : Finset G) : Prop :=
  J = {h,g} ∨ ∃ x ∈ O t, J = insert b ((O t).erase x)

abbrev TChosen (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (h g b : G) (J : Finset G) (σ : Equiv.Perm I) :=
  Chosen v O t (TOnly v O p t m) (TTicket O t h g b) J σ

structure TMarket (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g a b : G) (ρ : Equiv.Perm I) : Prop
    extends TwoLow v C rank O p t m h u g where
  ap : a ∈ O p
  bp : b ∈ O p
  ab : a ≠ b
  mixed : ∃ i, ¬ Home v O t i ∧ value v i (O i) < value v i {a,u}
  demand : ∃ j, TOnly v O p t m j ∧ value v j (O j) < value v j {a,g}
  bank : ∀ x ∈ O t, Whole v O {b,x}
  mpay : v m h ≤ value v m (O t) ∧ Heads v m (insert g (O p)) (value v m (O t))
  fixed : ∀ i, TOnly v O p t m i → ρ i = i
  fm : ρ m = m
  up : ∀ i, i ≠ m → value v i (O i) ≤ value v i (swapIn O p {a,u} (ρ i))

namespace TOnly
omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem np (hi : TOnly v O p t m i) : i ≠ p := fun e => hi.2.1 (by rw [e]; exact .refl)
omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem nm (hi : TOnly v O p t m i) : i ≠ m := fun e => hi.2.2 (by rw [e]; exact .refl)

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem bare (hi : TOnly v O p t m i) (off : i ≠ t) : i ∉ ({p,t,m} : Finset I) := by
  simp [hi.np,off,hi.nm]
end TOnly

namespace TMarket
variable (S : TMarket v C rank O p t m h u g a b ρ)
include S

theorem tz : TOnly v O p t m t := by
  obtain ⟨pt,_,tm⟩ := distinct S.paid
  exact ⟨.refl,fun path => pt (S.tsource.no_entry path),fun path => tm.symm (S.tsource.no_entry path)⟩

theorem j_out (xt : x ∈ O t) (out : ¬ TOnly v O p t m k) :
    value v k (insert b ((O t).erase x)) ≤ value v k (O k) := by
  obtain ⟨i,off,bid⟩ := S.mixed
  obtain ⟨j,jz,want⟩ := S.demand
  exact S.low_triple_outside S.ap S.bp S.ab off bid jz want xt S.bank out

theorem start : ∃ J σ, TChosen v O p t m h g b J σ := by
  obtain ⟨j,jz,want⟩ := S.demand
  have ac := (S.paid.active p (by simp)).2 S.ap
  have buy := want.trans_le (major_pair S.trial.nn S.hg (S.highest.best j a ac))
  have side (i) (path : Walk (Arc v O) i j) : TOnly v O p t m i := by
    have np : ¬ Home v O p i := fun w => jz.2.1 (w.trans path)
    have nm : ¬ Home v O m i := fun w => jz.2.2 (w.trans path)
    exact ⟨(S.origins i).resolve_left np |>.resolve_right nm,np,nm⟩
  obtain ⟨σ,ok⟩ := mount_of_path S.trial.clear
    (show TTicket O t h g b {h,g} from .inl rfl) jz.1 side buy
  exact choose_mount ⟨_,σ,ok⟩

theorem release (F : TChosen v O p t m h g b J σ)
    (hi : TOnly v O p t m i) (ok : TTicket O t h g b K)
    (bid : value v i (seated O t J σ i) < value v i K) :
    ∃ s y, ∃ τ : Equiv.Perm I, TOnly v O p t m s ∧ s ≠ t ∧ O s = {y} ∧ y ∉ C ∧
      (∀ j, v j y ≤ value v j (seated O t J σ j)) ∧
      (∀ j, ¬ TOnly v O p t m j → τ j = j) ∧
      (∀ j, value v j (seated O t J σ j) ≤
        value v j (swapIn (swapIn O t J) s K (τ j))) := by
  obtain ⟨k,src,path⟩ := source_path F.clear i
  have hk := OnSide.backward path hi
  have off : σ k ≠ t := fun e => (F.switch_forbidden e hk ok path).not_gt bid
  have side := F.stays k hk
  obtain ⟨y,yc,old⟩ := S.paid.bare _ (side.bare off)
  obtain ⟨ρ,rt⟩ := route F.clear path
  let τ := ρ.trans σ
  let Q := swapIn (swapIn O t J) (σ k) K
  have ends : τ i = σ k := congrArg σ rt.endslot
  have keep (j : I) (out : ¬ TOnly v O p t m j) : τ j = j := by
    have hj : ρ j = j := by
      by_contra ne
      exact out (OnSide.forward (rt.along j ne).1 hk)
    exact (congrArg σ hj).trans (F.fixed _ out)
  have rise (j : I) : value v j (seated O t J σ j) ≤ value v j (Q (τ j)) := by
    by_cases ji : j = i
    · subst j
      simpa only [Q,ends,swapIn_self] using bid.le
    have ne : τ j ≠ σ k := fun e => ji (τ.injective (e.trans ends.symm))
    rw [show Q (τ j) = seated O t J σ (ρ j) from swapIn_off K ne]
    rcases rt.loose j ji with e|gain
    · rw [e]
    exact le_of_lt gain.2.2
  refine ⟨σ k,y,τ,side,off,old,yc,?_,keep,rise⟩
  intro j
  by_cases hz : TOnly v O p t m j
  · have no : value v j (seated O t J σ k) ≤ value v j (seated O t J σ j) :=
      le_of_not_gt (fun e => src j ⟨hz,hk,e⟩)
    simpa only [seated_off off,old,value,sum_singleton] using no
  have no : value v j (O (σ k)) ≤ value v j (O j) :=
    le_of_not_gt fun e => hz (S.t_only_predecessor side e)
  simpa only [old,value,sum_singleton] using no.trans (F.gain j)

end TMarket
#print axioms TMarket.start
#print axioms TMarket.release
end
end EFXNPlusFive.CommonTopMenu
