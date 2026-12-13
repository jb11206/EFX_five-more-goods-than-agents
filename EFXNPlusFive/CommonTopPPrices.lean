import EFXNPlusFive.CommonTopPFlip

/-! Original t prices after the first crossing. The high pair a+u
pays every pair of T+b+g. A pad worth at least a cannot have its
own strict alternate, by the two-ticket price obstruction. -/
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


namespace Flip
variable (F : Flip v C rank O p t m h u g z a b)
include F

theorem hz : value v t {h,z} < value v t {a,u} :=
  (le_max_left ..).trans_lt F.top

theorem dtop : value v t (Ticket O t g z) < value v t {a,u} :=
  (le_max_right ..).trans_lt F.top

theorem high : v t h < value v t {a,u} :=
  (atom_le F.trial.nn _ (by simp)).trans_lt F.hz

theorem big : v t z < v t a ∧ v t z < v t u := by
  have key := F.hz
  rw [pair_price v t (F.toTwoLow.not_top F.zt),pair_price v t (F.au F.ap)] at key
  have cap := F.highest.best t
  constructor
  · linarith only [key,cap u F.uc]
  linarith only [key,cap a (F.pc F.ap)]

theorem companion : v t h < value v t {a,z} := by
  have old := F.oldM
  have high := F.dtop
  rw [F.old_t,pair_price v t F.toTwoLow.hu] at old
  rw [F.new_t,pair_price v t (F.au F.ap)] at high
  rw [pair_price v t (F.pt_ne F.ap F.zt)]
  linarith only [old,high,F.trial.nn t g]

theorem six_cap (hx : x ∈ insert b (insert g (O t)))
    (hy : y ∈ insert b (insert g (O t))) :
    value v t {x,y} ≤ value v t {a,u} := by
  have L := F.toTwoLow
  have S : insert b (insert g (O t)) ⊆ C :=
    insert_subset (F.pc F.bp) (insert_subset L.spare.mem (F.paid.active t (by simp)).2)
  have low (l : G) (hl : l ∈ insert b (insert g (O t))) :
      v t l ≤ v t z ∨ l ∈ Ticket O t g z := by
    simp only [mem_insert] at hl
    rcases hl with eq|eq|ht
    · exact .inl (eq ▸ F.bz)
    · exact .inl (eq ▸ F.gz)
    by_cases ez : l = z
    · exact .inl (ez ▸ le_rfl)
    exact .inr (mem_insert_of_mem (mem_erase.mpr ⟨ez,ht⟩))
  have small (l w : G) (lc : l ∈ C) (wc : w ∈ C) (lz : v t l ≤ v t z) :
      value v t {l,w} ≤ value v t {a,u} := by
    by_cases e : l = w
    · rw [← e,insert_eq_of_mem (mem_singleton_self l),value,sum_singleton]
      exact (F.highest.best t l lc).trans F.high.le
    apply le_trans _ F.hz.le
    rw [pair_price v t e,pair_price v t (L.not_top F.zt),add_comm]
    exact add_le_add (F.highest.best t w wc) lz
  rcases low _ hx with xz|xt
  · exact small x y (S hx) (S hy) xz
  rcases low _ hy with yz|yt
  · rw [pair_comm];exact small y x (S hy) (S hx) yz
  exact (mono_value F.trial.nn _ (insert_subset xt (singleton_subset_iff.mpr yt))).trans
    F.dtop.le

theorem cap_two (sub : Q ⊆ insert b (insert g (O t))) (size : Q.card = 2) :
    value v t Q ≤ value v t {a,u} := by
  obtain ⟨x,y,_,eq⟩ := card_eq_two.mp size
  subst Q
  exact F.six_cap (sub (by simp)) (sub (by simp))

theorem E_cap : Heads v t (insert u (O p)) (value v t {a,u}) := by
  apply pad_heads F.trial.nn F.pair
  · rw [F.pp,pair_price v t F.ab,pair_price v t (F.au F.ap)]
    exact add_le_add le_rfl (F.bz.trans F.big.2.le)
  intro x hx
  rw [F.pp,mem_insert,mem_singleton] at hx
  rcases hx with eq|eq
  · rw [eq]
  rw [eq,pair_price v t F.bu,pair_price v t (F.au F.ap)]
  exact add_le_add (F.bz.trans F.big.1.le) le_rfl

theorem blocked (wt : w ∈ O t) (high : v t a ≤ v t w) :
    Whole v O (Ticket O t g w) := by
  have price : value v t {a,u} ≤ value v t {h,w} := by
    rw [pair_price v t (F.au F.ap),pair_price v t (F.toTwoLow.not_top wt),add_comm]
    exact add_le_add (F.highest.best t u F.uc) high
  intro i
  apply le_of_not_gt
  intro bid
  rcases F.toTwoLow.any_obstruction F.mixed wt bid with over|⟨y,hy,over⟩
  · have sub : (O t).erase w ⊆ insert b (insert g (O t)) :=
      (erase_subset _ _).trans ((subset_insert _ _).trans (subset_insert ..))
    exact over.not_ge ((F.cap_two sub (by rw [card_erase_of_mem wt,F.triple])).trans price)
  exact over.not_ge ((F.E_cap y hy).trans price)

end Flip

#print axioms Flip.companion
#print axioms Flip.blocked

end
end EFXNPlusFive.CommonTopMenu
