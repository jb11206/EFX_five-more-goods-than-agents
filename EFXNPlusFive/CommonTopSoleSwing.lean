import EFXNPlusFive.CommonTopSole
import EFXNPlusFive.CommonBPost
import EFXNPlusFive.CommonFirst

/-! [1379] The actual private singleton and the source path to a strictly wanted alternate. -/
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

theorem TwoLow.exterior_swing (L : TwoLow v C rank O p t m h u g)
    (off : ¬ Home v O t i) (ip : i ≠ p)
    (bid : value v i (O i) < value v i J) :
    ∃ r x σ, r ∉ ({p,t,m} : Finset I) ∧ x ∉ C ∧ O r = {x} ∧
      value v p (O p) < v p x ∧
      (∀ j, j ≠ p → v j x ≤ value v j (O j)) ∧ Swing v O p t m (swapIn O r J) σ := by
  have own (d) (hd : d ∈ ({p,t,m} : Finset I)) (di : Walk (Arc v O) d i) : d = p := by
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with eq|eq|eq
    · exact eq
    · exact (off (eq ▸ di)).elim
    exact (off (L.inside.trans (eq ▸ di))).elim
  obtain ⟨r,x,hr,hx,old,pr,ri,charge⟩ := L.trial.private_first ip.symm own
  obtain ⟨σ,rt⟩ := route L.trial.clear ri
  have fp : σ p = p := by
    by_contra no
    exact hr (by rw [L.psource.no_entry (rt.along _ no).1];simp)
  have ft : σ t = t := by_contra (fun no => off (rt.along _ no).2)
  have fm : σ m = m := by_contra (fun no => off (L.inside.trans (rt.along _ no).2))
  have gain (j : I) : value v j (O j) ≤ value v j (swapIn O r J (σ j)) := by
    by_cases ji : j = i
    · rw [ji,rt.endslot,swapIn_self];exact bid.le
    rw [swapIn_off J (fun e => ji (σ.injective (e.trans rt.endslot.symm)))]
    rcases rt.loose j ji with fixed|better
    · rw [fixed]
    exact le_of_lt better
  refine ⟨r,x,σ,hr,hx,old,?_,?_,fp,ft,fm,fun j _ => gain j⟩
  · simpa only [Arc,old,value,sum_singleton] using pr
  intro j ne
  simpa only [old,value,sum_singleton] using charge j ne

namespace Sole
variable (F : Sole v C rank O p t m h u g a b)
include F

theorem off_alt (zt : z ∈ O t) (bid : value v i (O i) < value v i (Alt O t g z)) :
    ¬ Home v O t i := fun path => (F.alt_home zt i path).not_gt bid

theorem m_alt (zt : z ∈ O t) (bid : value v i (O i) < value v i (Alt O t g z)) :
    value v m (Alt O t g z) < v m h := F.alt_low F.paid_g zt bid F.inside

theorem t_gain (zt : z ∈ O t) (bid : value v i (O i) < value v i (Alt O t g z)) :
    value v t (O t) < value v t {h,z} := by
  have low := F.alt_low F.paid_g zt bid (.refl : Home v O t t)
  have bound := (mono_value F.trial.nn t (subset_insert g ((O t).erase z))).trans_lt low
  rw [pair_price v t (F.not_top zt),add_comm]
  have price : value v t (O t) = v t z + value v t ((O t).erase z) := by
    simpa only [value,insert_erase zt] using (sum_insert (notMem_erase z (O t)) (f := v t))
  rw [price]
  exact add_lt_add_right bound _

theorem m_head (zt : z ∈ O t) (bid : value v i (O i) < value v i (Alt O t g z))
    {w : ℝ} (high : v m h ≤ w) :
    Heads v m {h,z} w ∧ Heads v m (Alt O t g z) w :=
  ⟨Heads.raise (F.at_high F.h_core (F.tc zt) m) high,
    covered F.trial.nn ((F.m_alt zt bid).le.trans high)⟩

theorem away_head (zt : z ∈ O t) {w : ℝ} (rise : value v i (O i) ≤ w) :
    Heads v i {h,z} w ∧ Heads v i (Alt O t g z) w :=
  ⟨Heads.raise (F.pair_guarded F.h_core (F.tc zt) i) rise,Heads.raise (F.alt_heads zt i) rise⟩

theorem support (zt : z ∈ O t) (bid : value v i (O i) < value v i (Alt O t g z))
    (ip : i ≠ p) (f : G) (fe : f ∈ insert u (O p))
    (high : v m h ≤ value v m ((insert u (O p)).erase f))
    (dear : Heads v m (insert u (O p)) (value v m ((insert u (O p)).erase f))) :
    False := by
  obtain ⟨r,x,σ,hr,hx,old,px,priv,move⟩ :=
    F.exterior_swing (F.off_alt zt bid) ip bid
  have S := crossed F.E_parts zt F.hg
  have nn := F.trial.nn
  have tm := F.t_gain zt bid
  let E := insert u (O p)
  let K := E.erase f
  have hz := card_pair (F.not_top zt)
  have d3 := F.alt_three zt
  rcases le_total (value v m K) (v m x) with big|small
  · have cov (d) (hd : d ∈ insert x C) :
        d ∈ E ∨ d ∈ ({h,z} : Finset G) ∨ d ∈ ({x} : Finset G) ∨ d ∈ Alt O t g z := by
      rcases mem_insert.mp hd with eq|dc
      · simp [eq]
      exact ((S.cover _).mp dc).elim (fun dz => .inr (.inr (.inr dz))) (fun e =>
        e.elim (fun hh => .inr (.inl hh)) (fun ee => .inl ee))
    apply Swing.close4 F.trial hr old cov
      (by rw [show E.card = 3 from F.Ecard,hz,card_singleton,d3]) σ
    let test := fun j w => Heads v j E w ∧ Heads v j {h,z} w ∧ Heads v j {x} w ∧
      Heads v j (Alt O t g z) w
    apply Swing.bills (P:=E) (T:={h,z}) (M:={x}) move F.paid (test := test)
    · have rise := mono_value nn p (subset_insert u (O p))
      have cost := F.away_head zt rise
      exact ⟨covered nn le_rfl,cost.1,bare_heads (((nn p h).trans (F.setup.cap p)).trans rise),cost.2⟩
    · have cost := F.away_head zt tm.le
      exact ⟨Heads.raise (F.oldE (distinct F.paid).1.symm) tm.le,cost.1,
        bare_heads (((nn t h).trans (F.setup.cap t)).trans tm.le),cost.2⟩
    · have cost := F.m_head zt bid (high.trans big)
      unfold test;rw [value,sum_singleton]
      exact ⟨Heads.raise dear big,cost.1,bare_heads (nn m x),cost.2⟩
    intro j away
    have up := move.gain j away
    have cost := F.away_head zt up
    exact ⟨Heads.raise (F.oldE (fun e => away (by rw [e];simp))) up,cost.1,
      bare_heads (((nn j h).trans (F.setup.cap j)).trans up),cost.2⟩
  have cov (d) (hd : d ∈ insert x C) :
      d ∈ ({x,f} : Finset G) ∨ d ∈ ({h,z} : Finset G) ∨ d ∈ K ∨ d ∈ Alt O t g z := by
    rcases mem_insert.mp hd with eq|dc
    · simp [eq]
    rcases (S.cover d).mp dc with dz|hzd|ee
    · exact .inr (.inr (.inr dz))
    · exact .inr (.inl hzd)
    by_cases eq : d = f
    · simp [eq]
    exact .inr (.inr (.inl (mem_erase.mpr ⟨eq,ee⟩)))
  have fc := S.core_right fe
  have xf := card_pair (show x ≠ f from fun e => hx (e ▸ fc))
  have kc : K.card = 2 := by unfold K E;rw [card_erase_of_mem fe,F.Ecard]
  apply Swing.close4 F.trial hr old cov (by rw [xf,hz,kc,d3]) σ
  let test := fun j w => Heads v j {x,f} w ∧ Heads v j {h,z} w ∧ Heads v j K w ∧
    Heads v j (Alt O t g z) w
  have claims (j : I) (w : ℝ) (up : value v j (O j) ≤ w) (good : v j x ≤ w) :
      test j w := by
    have cost := F.away_head zt up
    exact ⟨pair_heads nn good ((F.paid.paid j f fc).trans up),cost.1,
      Heads.raise (F.atom_pair ((erase_subset f E).trans S.core_right) kc j)
        ((F.setup.cap j).trans up),cost.2⟩
  apply Swing.bills (P:={x,f}) (T:={h,z}) (M:=K) move F.paid (test := test)
  · have lift := atom_le nn p (show x ∈ ({x,f} : Finset G) by simp)
    exact claims _ _ (px.le.trans lift) lift
  · exact claims _ _ tm.le ((priv _ (distinct F.paid).1.symm).trans tm.le)
  · have cost := F.m_head zt bid high
    exact ⟨pair_heads nn small ((F.highest.best m f fc).trans high),cost.1,covered nn le_rfl,cost.2⟩
  intro j away
  have up := move.gain j away
  exact claims _ _ up ((priv _ (fun e => away (by rw [e];simp))).trans up)

end Sole

#print axioms TwoLow.exterior_swing
#print axioms Sole.support

end
end EFXNPlusFive.CommonTopMenu
