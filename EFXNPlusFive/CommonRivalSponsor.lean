import EFXNPlusFive.CommonRivalFunds
import EFXNPlusFive.CommonDepositLead

/-!
# Positive inside starts for a real crossed ticket [1236 §3]

Keep the changed outer seating, remount the internal suffix, and put the
starting singleton on t. Swapping p and m then uses the same private
sponsor w and the same physical reserve h+y. No predecessor ticket remains.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s d n : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem suffix (po : Pose v O p t m D (O m) V ρ)
    (start : Starting v O t m a u d f) (H : Finset G) :
    ∃ η : Equiv.Perm I, η m = m ∧ η p = ρ p ∧ η t = d ∧
      ∀ r, r ≠ m → value v r (V r) ≤ value v r (board O p t m D {a,u} H (η r)) := by
  obtain ⟨δ,fp,ft,fm,fixed,gain⟩ := Starting.shift R0.toTwoLow R0.inside start
  obtain ⟨pt,pm,tm⟩ := distinct R0.paid
  obtain ⟨td,dt,dm⟩ := start.path.1
  have dp : d ≠ p := fun eq => R0.outside (eq ▸ td)
  let η := (δ.trans (Equiv.swap d t)).trans ρ
  have mt : η m = m := by
    simp [η,fm,Equiv.swap_apply_of_ne_of_ne dm.symm tm.symm,po.frozen _ R0.inside]
  have pp : η p = ρ p := by
    simp [η,fp,Equiv.swap_apply_of_ne_of_ne dp.symm pt]
  have tt : η t = d := by simp [η,ft,po.frozen _ td]
  refine ⟨η,mt,pp,tt,?_⟩
  intro r rm
  by_cases rt : r = t
  · rw [rt,po.home _ .refl,tt]
    simpa [board,dp,dt,dm,start.held,value] using start.gains.le
  have nt : δ r ≠ t := fun eq => rt (δ.injective (eq.trans ft.symm))
  have nm : δ r ≠ m := fun eq => rm (δ.injective (eq.trans fm.symm))
  by_cases hit : δ r = d
  · have tr : Home v O t r := by
      by_contra no
      exact no ((hit.symm.trans (fixed r (fun e => no e.1))) ▸ td)
    have price := gain r
    rw [hit,swapIn_self] at price
    simpa [η,hit,po.frozen.hole,board,pt.symm,po.home r tr] using price
  have ei : η r = ρ (δ r) := by simp [η,Equiv.swap_apply_of_ne_of_ne hit nt]
  have nm' : ρ (δ r) ≠ m := fun eq => nm (ρ.injective (eq.trans (po.frozen _ R0.inside).symm))
  have nt' : ρ (δ r) ≠ t := fun eq => nt (ρ.injective (eq.trans po.frozen.hole.symm))
  have kept : board O p t m D {a,u} H (η r) = V (δ r) := by
    simp [po.mounts,ei,board,nm',nt']
  rw [kept]
  by_cases tr : InsideY v O t m r
  · have tgt : InsideY v O t m (δ r) := by
      by_contra no
      rw [δ.injective (fixed (δ r) no)] at no
      exact no tr
    rw [po.home _ tr.1,po.home _ tgt.1]
    simpa only [swapIn_off _ hit] using gain r
  rw [fixed r tr]

theorem Switch.s_high (turn : R0.Switch V ρ l) (protect : R0.Protection)
    (start : Starting v O t m a u d f) (low : v m f ≤ v m w)
    (floor : value v p {h,b} ≤ v p f) : value v p {h,y} < v p f := by
  have size : 2 ≤ ({b,x,g} : Finset G).card := by rw [R0.j_size];decide
  have hy := R0.hz_ne R0.yt
  have sub : ({h,y} : Finset G) ⊆ {z,h,y} := subset_insert _ _
  have patch := R0.j_stock.trim size (card_pair R0.cu).ge (card_pair hy).ge sub
  obtain ⟨η,fm,fp,ft,gain⟩ := R0.suffix turn.pose start {h,y}
  obtain ⟨pt,pm,tm⟩ := distinct R0.paid
  obtain ⟨td,dt,dm⟩ := start.path.1
  have dp : d ≠ p := fun eq => R0.outside (eq ▸ td)
  let π := (Equiv.swap p m).trans η
  let Y := fun i => board O p t m {b,x,g} {a,u} {h,y} (π i)
  have yp : Y p = {h,y} := by simp [Y,π,board,fm,pm.symm,tm.symm]
  have ym : Y m = {w} := by
    have away := R0.away_slot
    simp only [mem_insert,mem_singleton,not_or] at away
    simp [Y,π,board,fp,turn.pin,away.1,away.2.1,away.2.2,R0.original]
  have yt : Y t = {f} := by
    simp [Y,π,board,Equiv.swap_apply_of_ne_of_ne pt.symm tm,ft,dp,dt,dm,start.held]
  have more (r : I) (rp : r ≠ p) (rm : r ≠ m) : value v r (V r) ≤ value v r (Y r) := by
    simpa only [Y,π,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne rp rm] using gain r rm
  apply lt_of_not_ge
  intro cheap
  have pay (r : I) : v r h ≤ value v r (Y r) ∧
      Buys v {b,x,g} {a,u} {h,y} r (value v r (Y r)) := by
    have high : v r h ≤ value v r (Y r) := by
      by_cases rp : r = p
      · rw [rp,yp];exact atom_le R0.trial.nn _ (by simp)
      by_cases rm : r = m
      · rw [rm,ym];simpa only [value,sum_singleton] using R0.mh
      exact (R0.setup.cap r).trans ((turn.pose.rise r).trans (more r rp rm))
    refine ⟨high,?_,Heads.raise (R0.at_high (R0.pc R0.ap) R0.uc _) high,
      Heads.raise (R0.at_high R0.toTwoLow.h_core (R0.tc R0.yt) _) high⟩
    by_cases rp : r = p
    · rw [rp,yp]
      exact heads_of_ge R0.trial.nn ((R0.j_price (.inr rfl)).trans (floor.trans cheap))
    by_cases rm : r = m
    · rw [rm,ym,value,sum_singleton]
      exact heads_of_ge R0.trial.nn ((R0.j_price (.inl R0.inside)).trans (R0.dear (.inl rfl)).le)
    exact Heads.raise (R0.j_old r) ((turn.pose.rise r).trans (more r rp rm))
  obtain ⟨_,paid⟩ := patch.paid_board R0.trial.nn R0.paid R0.highest π pay
  have fc : f ∉ C := by
    obtain ⟨e,ec,eq⟩ := R0.paid.bare d (by simp [dp,dt,dm])
    rw [singleton_inj.mp (start.held.symm.trans eq)]
    exact ec
  apply R0.bare_free paid fc
  intro r
  change v r f ≤ value v r (Y r)
  by_cases rp : r = p
  · rwa [rp,yp]
  by_cases rm : r = m
  · rw [rm,ym,value,sum_singleton];exact low
  by_cases rt : r = t
  · rw [rt,yt,value,sum_singleton]
  apply le_trans _ (more r rp rm)
  by_cases tr : Home v O t r
  · exact (start.privateR r tr rt).trans (turn.pose.rise r)
  have pricing := protect.labels r ⟨rp,tr⟩ d start.path
  rw [start.held,value,sum_singleton] at pricing
  exact pricing.trans (turn.rise r)

#print axioms suffix
#print axioms Switch.s_high
end Rivals
end EFXNPlusFive.CommonTopMenu
