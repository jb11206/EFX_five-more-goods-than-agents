import EFXNPlusFive.CommonTopTBlock

/-! If the chosen ticket is the high pair, give the triple plus the complementary arm to the old high row. -/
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

namespace TMarket
variable (S : TMarket v C rank O p t m h u g a b ρ)
include S

theorem high (F : TChosen v O p t m h g b {h,g} σ) : False := by
  let π := σ.trans ρ
  let Y := board O p t m {a,u} {h,g} (insert b (O t))
  obtain ⟨_,pm,tm⟩ := distinct S.paid
  have ac := (S.paid.active p (by simp)).2 S.ap
  have uc := (S.paid.active m (by simp)).2 S.at_u
  have rise (i) (im : i ≠ m) : value v i (seated O t {h,g} σ i) ≤ value v i (Y (π i)) := by
    by_cases iz : TOnly v O p t m i
    · have st := F.stays i iz
      simp only [Y,π,Equiv.trans_apply,S.fixed _ st,board,ite_eq_right st.np,ite_eq_right st.nm,
        seated,swapIn,le_refl]
    obtain ⟨nt,nm,_⟩ := S.apart iz im
    have it : i ≠ t := fun e => iz (by rw [e];exact S.tz)
    simpa only [seated,F.fixed _ iz,ite_eq_right it,Y,π,Equiv.trans_apply,board,
      ite_eq_right nt,ite_eq_right nm,swapIn] using S.up i im
  apply S.trial.no
  apply board_finish S.trial.nn S.paid (S.exterior_parts S.ap S.bp S.ab).flip π
  intro i
  change Buys v {a,u} {h,g} (insert b (O t)) i (value v i (Y (π i)))
  by_cases im : i = m
  · subst i
    have fm := F.fixed m (fun hz => hz.nm rfl)
    have eq : Y (π m) = insert b (O t) := by simp [π,fm,S.fm,Y,board,pm.symm,tm.symm]
    rw [eq]
    have high := S.mpay.1.trans (mono_value S.trial.nn m (subset_insert b (O t)))
    exact ⟨Heads.raise (S.at_high ac uc m) high,
      Heads.raise (S.at_high S.h_core S.spare.mem m) high,self_heads S.trial.nn m _⟩
  have up := (F.gain i).trans (rise i im)
  refine ⟨Heads.raise (S.pair_guarded ac uc i) up,
    Heads.raise (S.pair_guarded S.h_core S.spare.mem i) up,?_⟩
  intro x hx
  by_cases xb : x = b
  · subst x
    exact (mono_value S.trial.nn i (erase_insert_subset b (O t))).trans ((S.tsource i).trans up)
  have xt := (mem_insert.mp hx).resolve_left xb
  rw [erase_insert_of_ne (Ne.symm xb)]
  by_cases iz : TOnly v O p t m i
  · exact (S.block F xt (.inl ⟨rfl,rfl⟩) iz).trans (rise i im)
  exact (S.j_out xt iz).trans up

theorem nonZ (iz : ¬ TOnly v O p t m i) :
    Heads v i (insert g (O p)) (value v i (O i)) := by
  apply pad_heads S.trial.nn S.pair (S.psource i)
  intro x hx
  have pc := (S.paid.active p (by simp)).2 hx
  by_cases pi : Home v O p i
  · have diff : x ≠ g := fun e => S.spare.free p (e ▸ hx)
    have sub : ({x,g} : Finset G) ⊆ insert g (O p) :=
      insert_subset (mem_insert_of_mem hx) (singleton_subset_iff.mpr (mem_insert_self _ _))
    exact S.trial.no_local (by simp) S.spare.mem S.spare.free sub (card_pair diff).ge
      (S.pair_guarded pc S.spare.mem) pi
  have mi : Home v O m i := by
    by_contra nm
    exact iz ⟨(S.origins i).resolve_left pi |>.resolve_right nm,pi,nm⟩
  exact (major_pair S.trial.nn S.hg (S.highest.best i x pc)).trans (S.shut_m i mi)

theorem final_parts : Parts C (insert g (O p)) (O t) (O m) := by
  have r : Parts (insert g (O m)) {g} ∅ (O m) := by
    refine ⟨fun y => by simp,fun y _ => notMem_empty _,?_,fun y hy => (notMem_empty y hy).elim⟩
    intro y hy
    rw [mem_singleton.mp hy]
    exact S.toTwoLow.spare.free m
  simpa using parts_of_old S.paid S.toTwoLow.spare r

end TMarket
#print axioms TMarket.high
#print axioms TMarket.nonZ
#print axioms TMarket.final_parts
end
end EFXNPlusFive.CommonTopMenu
