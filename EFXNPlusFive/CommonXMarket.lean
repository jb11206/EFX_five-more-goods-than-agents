import EFXNPlusFive.CommonXPair
import EFXNPlusFive.CommonTOnlyPush
import EFXNPlusFive.CommonTopTSide

/-! The complete same-arm positive exterior entrance to the t-only
selector. The exterior auction changes exactly one original slot r.
A transposition relabels that *slot*, leaving its released singleton
physically seated at p; it is not added to m's or t's bundle. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem x_market (inside : Home v O t m) (mix : HomeMixed v O p t u)
    (paid_g : ∀ l q, q ∈ O t → value v l {q,g} ≤ value v l (O l))
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (off : ¬ Home v O t i) (ip : i ≠ p) (bid : value v i (O i) < value v i {a,u})
    (jz : TOnly v O p t m j) (want : value v j (O j) < value v j {a,g}) :
    ∃ ρ, TMarket v C rank O p t m h u g a b ρ := by
  obtain ⟨r,x,rr,xc,old,first,ri,priv⟩ := L.exterior_private inside off ip
  have xp : value v p (O p) < v p x := by simpa only [Arc,old,value,sum_singleton] using first
  have side : BankSide v O p t r :=
    ⟨fun tr => off (tr.trans ri),fun e => rr (by simp [e])⟩
  obtain ⟨tv,hv⟩ := L.exterior_sponsor inside off rr xc old ri first priv ha hb ab jz bid want
  obtain ⟨σ,F,_,fail⟩ := L.x_sponsor inside mix paid_g ha hb ab jz.1 jz.2.1 jz.2.2 want
    ip off bid side ri old priv xp tv.le hv.le
  have bank := L.x_pair_prices inside mix paid_g ha hb ab off bid jz want fail
    (fun _ dt _ kz kBid _ ft fd =>
      L.exterior_pair_push inside off rr xc old ri first priv ha hb ab bid dt kz kBid ft fd)
  have high := (atom_le L.trial.nn m (mem_insert_self h {g})).trans hv.le
  have bounds (z : G) (hz : z ∈ O t) :=
    L.exterior_b_triple inside off rr old ri priv xp ha hb ab jz bid want high bank hz
  obtain ⟨ht,_,pay⟩ := L.m_terminal inside paid_g ha hb ab tv.le hv.le fail
    (fun z hz => (bounds z hz).le)
  let ρ := σ.trans (Equiv.swap p r)
  have fix (l : I) (tl : Home v O t l) : ρ l = l := by
    have lp : l ≠ p := fun e => (distinct L.paid).1.symm (L.psource.no_entry (e ▸ tl))
    have lr : l ≠ r := fun e => side.1 (e ▸ tl)
    exact (congrArg (Equiv.swap p r) (F.fixed l (fun zl => zl.1 tl))).trans
      (Equiv.swap_apply_of_ne_of_ne lp lr)
  refine ⟨ρ,L,ha,hb,ab,⟨i,off,bid⟩,⟨j,jz,want⟩,fun z hz l => bank l z hz,
    ⟨ht.le,pay⟩,fun _ hl => fix _ hl.1,fix _ inside,?_⟩
  intro l _
  have fp := F.fixed p (fun hp => hp.2 rfl)
  by_cases lp : l = p
  · rw [lp]
    simpa only [ρ,Equiv.trans_apply,fp,Equiv.swap_apply_left,swapIn_off _ side.2,old,
      value,sum_singleton] using xp.le
  apply (F.gain _).trans
  have np : σ l ≠ p := fun e => lp (σ.injective (e.trans fp.symm))
  by_cases eq : σ l = r
  · simp [ρ,eq,seated]
  simp only [ρ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne np eq,swapIn_off _ np,
    seated_off eq,le_refl]

end TwoLow
#print axioms TwoLow.x_market
end
end EFXNPlusFive.CommonTopMenu

