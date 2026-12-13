import EFXNPlusFive.CommonTopEconomyMotion

/-! [1034,1063] The full economic cut with arbitrary mixed claims. Each transfer of a high original deletion names the omitted physical label. -/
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


namespace OpenAlt
variable (F : OpenAlt v C rank O p t m h u g z a b)
include F

theorem create (tk : Home v O t k)
    (fund : FundedAt v O k h (Alt O t g z) (insert z (O p))) :
    Zone v C rank O p t m h u g z a b ∧ ∃ A σ, Market v O p t m g a b z A σ := by
  obtain ⟨B,τ,E,home,bz⟩ := F.start tk fund
  have Z : Zone v C rank O p t m h u g z a b := ⟨F,F.old_bank E bz⟩
  exact ⟨Z,B,τ,Z.stage0 E home⟩

theorem finance (yt : y ∈ O t) (base : Parts C P Q (O m))
    (wq : w ∈ Q) (pool : w ∈ Loose O t b g y)
    (bill : v k h + v k h ≤ value v k P + value v k (Q.erase w)) :
    Sufficient v k h {a,y} (Loose O t b g y) := by
  have total := base.exchange (F.loose yt) v k
  have eq (U : Finset G) (wu : w ∈ U) : value v k U = v k w + value v k (U.erase w) := by
    simpa only [value,insert_erase wu] using (sum_insert (notMem_erase w U) (f := v k))
  by_cases high : v k h ≤ value v k {a,y}
  · exact .inl high
  refine .inr ⟨_,erase_ssubset pool,by rw [card_erase_of_mem pool,F.size yt];decide,?_⟩
  rw [eq _ wq,eq _ pool] at total
  linarith only [bill,total,high]

theorem pay_b (yt : y ∈ O t) (hc : c ∈ Alt O t g y)
    (price : v k h ≤ value v k {b,c}) : Sufficient v k h {a,y} (Loose O t b g y) := by
  have bc : b ≠ c := fun eq => (show b ∉ Alt O t g y by simp [Alt,F.bg,F.bt]) (eq ▸ hc)
  have sub : ({b,c} : Finset G) ⊆ Loose O t b g y :=
    insert_subset_insert b (singleton_subset_iff.mpr hc)
  exact .inr ⟨_,⟨sub,fun le => by
    have sz := card_le_card le;rw [F.size yt,card_pair bc] at sz;omega⟩,(card_pair bc).ge,price⟩

theorem cheap (tk : Home v O t k) : value v k (Alt O t g z) < v k h := by
  by_contra! high
  obtain ⟨Z,A,σ,E⟩ := F.create tk (.inl high)
  obtain ⟨w,hw,dear⟩ := Z.counter E tk high
  have cap := high.trans dear.le
  apply Z.stop E tk (add_le_add high (cap.trans (mono_value F.trial.nn _ (erase_subset ..))))
  intro y yt
  by_cases eq : y = z
  · subst y
    have fresh : b ∉ Alt O t g z := by simp [Alt,F.bg,F.bt]
    exact .inr ⟨_,ssubset_insert fresh,(by rw [F.alt_three F.zt];decide),high⟩
  have zp : z ∈ Alt O t g y := mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm eq,F.zt⟩)
  by_cases wa : w = a
  · rw [wa,F.pp,erase_insert_of_ne (F.ax F.zt).symm,
      erase_insert (show a ∉ ({b} : Finset G) by simp [F.ab]),pair_comm z b] at cap
    exact F.pay_b yt zp cap
  apply F.finance yt (F.parts F.zt) hw _ (add_le_add high cap)
  rw [F.pp,mem_insert,mem_insert,mem_singleton] at hw
  rcases hw with wz|bad|wb
  · rw [wz];exact mem_insert_of_mem zp
  · exact (wa bad).elim
  rw [wb];exact mem_insert_self _ _

theorem economic (tk : Home v O t k) (high : v k h ≤ value v k (O t)) (hc : c ∈ O p) :
    value v k {c,g} < v k h := by
  by_contra! price
  have alt := F.cheap tk
  have gz : v k g < v k z := by
    have low := alt.trans_le high
    have T : value v k (O t) = v k z + value v k ((O t).erase z) := by
      simpa only [value,insert_erase F.zt] using
        (sum_insert (notMem_erase z (O t)) (f := v k))
    rw [T,Alt,value,sum_insert (show g ∉ (O t).erase z from fun e =>
      F.toTwoLow.spare.free t (mem_erase.mp e).2)] at low
    exact lt_of_add_lt_add_right low
  have cz := F.distinct_pt hc F.zt
  have cg : c ≠ g := fun e => F.toTwoLow.spare.free p (e ▸ hc)
  have highpair : v k h ≤ value v k {c,z} := by
    apply price.trans
    rw [pair_price v k cg,pair_price v k cz]
    exact add_le_add le_rfl gz.le
  have sub : ({c,z} : Finset G) ⊂ insert z (O p) := by
    refine ⟨insert_subset (mem_insert_of_mem hc) (singleton_subset_iff.mpr (by simp)),?_⟩
    intro le
    have size := card_le_card le
    have free : z ∉ O p := fun hz => F.distinct_pt hz F.zt rfl
    rw [card_insert_of_notMem free,F.pair,card_pair cz] at size
    omega
  obtain ⟨Z,_,_,E⟩ := F.create tk (.inr ⟨_,sub,(card_pair cz).ge,
    F.pair_guarded (F.pc hc) (F.tc F.zt),highpair⟩)
  apply Z.stop E tk
  · rw [← F.base.exchange (F.parts F.zt)]
    exact add_le_add (price.trans (mono_value F.trial.nn _
      (insert_subset (mem_insert_of_mem hc) (singleton_subset_iff.mpr (by simp))))) high
  intro y yt
  rw [F.pp,mem_insert,mem_singleton] at hc
  rcases hc with ca|cb
  · rw [ca] at price
    apply F.finance yt F.base.swap (mem_insert_of_mem F.bp)
      (show b ∈ Loose O t b g y by simp [Loose])
    apply add_le_add high
    rw [F.pp,erase_insert_of_ne F.bg.symm,erase_insert_of_ne F.ab,erase_singleton,
      insert_empty_eq,pair_comm g a]
    exact price
  rw [cb] at price
  exact F.pay_b yt (mem_insert_self _ _) price

end OpenAlt

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem alt_low (paid_g : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (hz : z ∈ O t) (bid : value v i (O i) < value v i (Alt O t g z)) (tk : Home v O t k) :
    value v k (Alt O t g z) < v k h := by
  have F : Calm v C rank O p t m h u g := ⟨L,paid_g⟩
  obtain ⟨a,b,pp,ab,want⟩ := F.arms
  exact (show OpenAlt v C rank O p t m h u g z a b from
    ⟨F,hz,pp,ab,want,i,bid⟩).cheap tk

theorem arm_low (paid_g : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (tk : Home v O t k) (high : v k h ≤ value v k (O t)) (ha : a ∈ O p) :
    value v k {a,g} < v k h := by
  have F : Calm v C rank O p t m h u g := ⟨L,paid_g⟩
  obtain ⟨x,y,pp,ab,want⟩ := F.arms
  obtain ⟨z,hz,i,bid⟩ := L.alternate_buyer
  exact (show OpenAlt v C rank O p t m h u g z x y from
    ⟨F,hz,pp,ab,want,i,bid⟩).economic tk high ha

end TwoLow

#print axioms TwoLow.alt_low
#print axioms TwoLow.arm_low

end
end EFXNPlusFive.CommonTopMenu
