import EFXNPlusFive.CommonTopTCount

/-! The two original ticket types cannot coexist after an actual bare-label release. -/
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

theorem apart (out : ¬ TOnly v O p t m i) (im : i ≠ m) :
    ρ i ≠ t ∧ ρ i ≠ m ∧ ¬ TOnly v O p t m (ρ i) := by
  have no : ¬ TOnly v O p t m (ρ i) :=
    fun hi => out ((ρ.injective (S.fixed _ hi)) ▸ hi)
  exact ⟨fun e => no (by rw [e];exact S.tz),fun e => im (ρ.injective (e.trans S.fm.symm)),no⟩

theorem block (F : TChosen v O p t m h g b J σ) (xt : x ∈ O t)
    (cross : (J = {h,g} ∧ K = insert b ((O t).erase x)) ∨
      (J = insert b ((O t).erase x) ∧ K = {h,g}))
    (hi : TOnly v O p t m i) : value v i K ≤ value v i (seated O t J σ i) := by
  by_contra! bid
  have ok : TTicket O t h g b K :=
    cross.elim (fun v => .inr ⟨_,xt,v.2⟩) (fun v => .inl v.2)
  obtain ⟨s,z,τ,zs,st,old,zc,pz,keep,rise⟩ := S.release F hi ok bid
  have room (y w : G) : ({y,w} : Finset G).card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le y ({w} : Finset G)
  have triple : (insert b ((O t).erase x)).card ≤ 3 := by
    apply (card_insert_le ..).trans
    rw [card_erase_of_mem xt,S.triple]
  have small : ({a,u} : Finset G).card + J.card + ({z,x} : Finset G).card + K.card ≤ 9 := by
    have au := room a u
    have zx := room z x
    have := room h g
    rcases cross with ⟨fj,fk⟩|⟨fj,fk⟩ <;> rw [fj,fk] <;> omega
  have cov (w : G) (hw : w ∈ insert z C) :
      w ∈ ({a,u} : Finset G) ∨ w ∈ J ∨ w ∈ ({z,x} : Finset G) ∨ w ∈ K := by
    rcases mem_insert.mp hw with eq|wc
    · exact .inr (.inr (.inl (by simp [eq])))
    rcases ((S.exterior_parts S.ap S.bp S.ab).cover w).mp wc with wa|wt|wh
    · exact .inl wa
    · by_cases wx : w = x
      · exact .inr (.inr (.inl (by simp [wx])))
      have wd : w ∈ insert b ((O t).erase x) := by simpa [wx] using wt
      rcases cross with ⟨_,fk⟩|⟨fj,_⟩
      · exact .inr (.inr (.inr (fk.symm ▸ wd)))
      · exact .inr (.inl (fj.symm ▸ wd))
    rcases cross with ⟨fj,_⟩|⟨_,fk⟩
    · exact .inr (.inl (fj.symm ▸ wh))
    · exact .inr (.inr (.inr (fk.symm ▸ wh)))
  let π := τ.trans ρ
  let A := board (swapIn O s K) p t m {a,u} J {z,x} ∘ π
  obtain ⟨_,pm,tm⟩ := distinct S.paid
  have at_m : A m = {z,x} := by
    have km := keep m (fun z => z.nm rfl)
    simp [A,π,km,S.fm,board,pm.symm,tm.symm]
  have side (j) (jz : TOnly v O p t m j) : TOnly v O p t m (τ j) := by
    by_contra out
    exact out (by rw [τ.injective (keep _ out)];exact jz)
  have lookup (j) (jz : TOnly v O p t m j) :
      A j = swapIn (swapIn O t J) s K (τ j) := by
    have hz := side j jz
    simp only [A,Function.comp_apply,π,Equiv.trans_apply,S.fixed _ hz,board,ite_eq_right hz.np,
      ite_eq_right hz.nm]
    by_cases js : τ j = s
    · simp [js,st,swapIn]
    simp [swapIn,js]
  have outpay (j) (jm : j ≠ m) (no : ¬ TOnly v O p t m j) :
      value v j (seated O t J σ j) ≤ value v j (A j) := by
    obtain ⟨nt,nm,ns⟩ := S.apart no jm
    have outside : ρ j ≠ s := fun e => ns (by rw [e]; exact zs)
    have jt : j ≠ t := fun e => no (by rw [e];exact S.tz)
    simpa only [seated,F.fixed _ no,ite_eq_right jt,A,Function.comp_apply,π,
      Equiv.trans_apply,keep _ no,board,ite_eq_right nt,ite_eq_right nm,ite_eq_right outside,swapIn]
      using S.up j jm
  have exact4 := Swing.unique4 S.trial (zs.bare st) old cov small
  refine S.count (A := A) xt zs old zc (by simp [at_m])
    (fun i j y yi yj => π.injective (exact4 _ _ y yi yj)) ?_ ?_ ?_
  · intro j jz
    rw [lookup j jz]
    by_cases js : τ j = s
    · rw [js,swapIn_self]
      exact cross.elim (fun v => .inr (.inl v.2)) (fun v => .inl v.2)
    rw [swapIn_off K js]
    by_cases jt : τ j = t
    · rw [jt,swapIn_self]
      exact cross.elim (fun v => .inl v.1) (fun v => .inr (.inl v.1))
    rw [swapIn_off J jt]
    obtain ⟨y,yc,eq⟩ := S.paid.bare _ ((side j jz).bare jt)
    exact .inr (.inr ⟨τ j,y,side j jz,eq,yc,eq⟩)
  · intro j jm
    have paid : value v j (seated O t J σ j) ≤ value v j (A j) := by
      by_cases jz : TOnly v O p t m j
      · rw [lookup j jz];exact rise j
      exact outpay j jm jz
    have old' := (F.gain j).trans paid
    have hh := (S.paid.paid j h S.h_core).trans old'
    refine ⟨hh,Heads.raise (S.low_triple_guard xt S.bank j) old',?_⟩
    rw [at_m]
    exact pair_heads S.trial.nn ((pz j).trans paid)
      ((S.highest.best j x ((S.paid.active t (by simp)).2 xt)).trans hh)
  intro δ all
  apply Swing.close4 S.trial (zs.bare st) old cov small (δ.trans π)
  intro j
  obtain ⟨hh,hd,hn⟩ := all j
  rw [at_m] at hn
  have hp := Heads.raise (S.at_high ((S.paid.active p (by simp)).2 S.ap)
    ((S.paid.active m (by simp)).2 S.at_u) j) hh
  have hg := Heads.raise (S.at_high S.h_core S.spare.mem j) hh
  have bill : Swing.Bill v (swapIn O s K) p t m (δ.trans π) {a,u} J {z,x} j = value v j (A (δ j)) := rfl
  dsimp only
  rw [bill]
  rcases cross with ⟨fj,fk⟩|⟨fj,fk⟩
  · exact ⟨hp,by rw [fj];exact hg,hn,by rw [fk];exact hd⟩
  exact ⟨hp,by rw [fj];exact hd,hn,by rw [fk];exact hg⟩

end TMarket
#print axioms TMarket.block
end
end EFXNPlusFive.CommonTopMenu
