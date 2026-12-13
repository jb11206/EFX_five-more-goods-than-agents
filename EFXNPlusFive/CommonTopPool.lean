import EFXNPlusFive.CommonTopBare

/-! The two compulsory choices in the high-P omission, expressed on
physical pool partitions rather than named disjointness conventions. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {s d : I} {Q J U : Finset G} {q y w l : G}

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem Patch.flip (S : Patch C P T H) : Patch C P H T :=
  ⟨S.left,S.right,S.middle,S.ph,S.pt,fun x hh ht => S.th x ht hh⟩

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem Parts.flip (S : Parts C P T H) : Parts C P H T := S.swap.reverse.swap

omit [Fintype I] [Fintype G] in
theorem Parts.release (S : Parts C P (insert x J) H) (nx : x ∉ J) :
    Parts C P (insert x H) J := by
  refine ⟨?_,?_,fun y hp hj => S.pt y hp (mem_insert_of_mem hj),?_⟩
  · intro y;rw [S.cover]
    simp only [mem_insert,or_assoc,or_comm (a := y ∈ J)]
  · intro y hp hy
    rcases mem_insert.mp hy with eq|hh
    · exact S.pt y hp (mem_insert.mpr (Or.inl eq))
    exact S.ph y hp hh
  intro y hy hj
  rcases mem_insert.mp hy with eq|hh
  · exact nx (eq ▸ hj)
  exact S.th y (mem_insert_of_mem hj) hh

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem Parts.into (S : Parts C P T H) (p2 : 2 ≤ P.card)
    (q2 : 2 ≤ Q.card) (h2 : 2 ≤ H.card) (sub : Q ⊆ T) : Patch C P Q H :=
  (S.flip.trim p2 h2 q2 sub).flip

omit [Fintype I] [Fintype G] in
theorem Parts.back (S : Parts C P (insert x J) H) (nx : x ∉ J) :
    Parts C J (insert x P) H := S.reverse.release nx |>.reverse

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem Parts.core_middle (S : Parts C P T H) : T ⊆ C :=
  fun y hy => (S.cover y).mpr (Or.inr (Or.inl hy))

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem Parts.core_right (S : Parts C P T H) : H ⊆ C :=
  S.flip.core_middle

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem Heads.raise {w w' : ℝ} (f : Heads v i P w) (le : w ≤ w') : Heads v i P w' :=
  fun x hx => (f x hx).trans le

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem guard_up (old : Early.Guarded v O P) (rise : Rise v O A) :
    Early.Guarded v A P :=
  fun i x hx => (old i x hx).trans (rise i)

namespace Pose
variable (D : Pose v O p t m P H A σ)
include D

omit [Fintype I] in
theorem direct (nn : ∀ i g, 0 ≤ v i g) (U : PaidThree v C {p,t,m} O)
    (S : Parts C P Q H)
    (payP : Early.Guarded v O P) (payH : Early.Guarded v O H)
    (payQ : Early.Guarded v A Q)
    (priceP : Heads v t P (value v t Q)) (priceH : Heads v t H (value v t Q)) :
    ∃ f, IsEFX v f := by
  obtain ⟨cov,uniq⟩ := D.full U S
  apply exists_efx_of_bundles v (Function.update A t Q) cov uniq
  intro i j x hx
  by_cases it : i = t
  · subst i;rw [Function.update_self]
    by_cases jt : j = t
    · rw [jt,Function.update_self];exact mono_value nn t (erase_subset _ _)
    rw [Function.update_of_ne jt] at hx ⊢
    by_cases jp : σ j = p
    · rw [D.left jp] at hx ⊢;exact priceP x hx
    by_cases jm : σ j = m
    · rw [D.right U jm] at hx ⊢;exact priceH x hx
    have nt : σ j ≠ t := fun eq => jt (σ.injective (eq.trans D.frozen.hole.symm))
    obtain ⟨q,_,eq⟩ := U.bare (σ j) (by simp [jp,nt,jm])
    rw [D.aside jp jm,eq] at hx ⊢
    exact bare_heads (sum_nonneg fun y _ => nn t y) x hx
  rw [Function.update_of_ne it]
  by_cases jt : j = t
  · rw [jt,Function.update_self] at hx ⊢;exact payQ i x hx
  rw [Function.update_of_ne jt] at hx ⊢
  exact (D.old_heads U payP payH j jt i x hx).trans (D.rise i)

end Pose

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem pair_guarded (xc : x ∈ C) (yc : y ∈ C) : Early.Guarded v O {x,y} :=
  fun i => pair_heads L.trial.nn (L.paid.paid i x xc) (L.paid.paid i y yc)

theorem at_high (xc : x ∈ C) (yc : y ∈ C) (i : I) : Heads v i {x,y} (v i h) :=
  pair_heads L.trial.nn (L.highest.best i x xc) (L.highest.best i y yc)

theorem p_pad (rise : Rise v O A) (hx : h ≠ x) (hxall : Whole v A {h,x}) :
    Early.Guarded v A (insert x (O p)) :=
  fun i => old_pad L.trial.nn L.pair ((L.psource i).trans (rise i))
    (fun y hy => L.highest.best i y ((L.paid.active p (by simp)).2 hy)) hx (hxall i)

/-- A released P cannot have a fully paid padded pool, whenever
the original P already buys the other two packets' heads at t. -/
theorem no_p_pad (D : Pose v O p t m P H A σ) (S : Parts C P (insert x (O p)) H)
    (payP : Early.Guarded v O P) (payH : Early.Guarded v O H)
    (priceP : Heads v t P (value v t (O p))) (priceH : Heads v t H (value v t (O p))) :
    ¬ Early.Guarded v A (insert x (O p)) := by
  intro paid
  have le := mono_value L.trial.nn t (subset_insert x (O p))
  exact L.trial.no (D.direct L.trial.nn L.paid S payP payH paid
    (Heads.raise priceP le) (Heads.raise priceH le))

theorem h_core : h ∈ C := (L.paid.active m (by simp)).2 L.at_m

end TwoLow

/-- The exact prices needed for the five-low omission. Notice that
the new whole mixed pairs are *not* declared guarded here. -/
structure FiveLow (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g : G) : Prop
    extends TwoLow v C rank O p t m h u g where
  high : v t h ≤ value v t (O p)
  oldPair : ∀ i a, a ∈ insert u (insert g (O t)) → ∀ b ∈ insert u (insert g (O t)),
    value v i {a,b} ≤ value v i (O i)
  pPair : ∀ a ∈ insert u (insert g (O t)), ∀ b ∈ insert u (insert g (O t)),
    value v t {a,b} ≤ value v t (O p)

namespace FiveLow
variable (F : FiveLow v C rank O p t m h u g)
include F

theorem off (hx : x ∈ insert u (insert g (O t))) : h ≠ x := by
  simp only [mem_insert] at hx
  rcases hx with rfl|rfl|hx
  · exact F.toTwoLow.hu
  · exact F.toTwoLow.hg
  exact F.toTwoLow.not_top hx

theorem h_head (hx : x ∈ insert u (insert g (O t))) :
    Heads v t {h,x} (v t h) :=
  F.toTwoLow.at_high F.toTwoLow.h_core (F.toTwoLow.U_core hx) t

theorem h_guard (hx : x ∈ insert u (insert g (O t))) :
    Early.Guarded v O {h,x} :=
  F.toTwoLow.pair_guarded F.toTwoLow.h_core (F.toTwoLow.U_core hx)

theorem cheap (sub : J ⊆ insert u (insert g (O t))) (three : J.card = 3) :
    Early.Guarded v O J ∧ Heads v t J (value v t (O p)) := by
  have two (y) (hy : y ∈ J) : ∃ a ∈ J, ∃ b ∈ J, J.erase y = {a,b} := by
    obtain ⟨a,b,_,eq⟩ := card_eq_two.mp
      (show (J.erase y).card = 2 by rw [card_erase_of_mem hy,three])
    exact ⟨a,mem_of_mem_erase (by rw [eq];simp),b,mem_of_mem_erase (by rw [eq];simp),eq⟩
  constructor
  · intro i y hy
    obtain ⟨a,ha,b,hb,eq⟩ := two y hy
    rw [eq]
    exact F.oldPair i a (sub ha) b (sub hb)
  intro y hy
  obtain ⟨a,ha,b,hb,eq⟩ := two y hy
  rw [eq]
  exact F.pPair a (sub ha) b (sub hb)

/-- With a physical H=h+x assigned, a wholly guarded four-pool
would give the excluded high-P terminal. -/
theorem four_stop (D : Pose v O p t m (O p) {h,x} A σ)
    (S : Parts C (O p) Q {h,x}) (hx : x ∈ insert u (insert g (O t)))
    (start : ∃ i, value v i (O i) ≤ value v i Q) : ¬ Early.Guarded v A Q := by
  intro pay
  have ph : Early.Guarded v O (O p) := fun i => F.toTwoLow.paid.efx i p
  have term := D.terminal F.trial.nn F.toTwoLow.paid S ph (F.h_guard hx) pay start
  have slots := (D.trident F.toTwoLow.paid Q).swap
  apply F.toTwoLow.high_trident term slots _ F.high (F.toTwoLow.P_heads t)
    (fun _ => F.h_head hx) (by simp) (fun ne => (ne rfl).elim)
  intro i j jt
  rw [Function.update_of_ne jt]
  exact D.old_heads F.toTwoLow.paid ph (F.h_guard hx) j jt i

/-- With a physical low triple assigned, the unguarded head of
the h+x+y pool is forced to be the new pair h+y. -/
theorem force_pair (D : Pose v O p t m (O p) J A σ)
    (S : Parts C (O p) (insert y {h,x}) J)
    (hx : x ∈ insert u (insert g (O t))) (hy : y ∈ insert u (insert g (O t)))
    (sub : J ⊆ insert u (insert g (O t))) (three : J.card = 3)
    (seen : ∃ i, value v i (O i) ≤ value v i {h,x}) (guard : Whole v A {h,x}) :
    ¬ Whole v A {h,y} := by
  intro blocked
  obtain ⟨j,hj⟩ := seen
  have start : ∃ i, value v i (O i) ≤ value v i (insert y {h,x}) :=
    ⟨j,hj.trans (mono_value F.trial.nn _ (subset_insert _ _))⟩
  have pay : Early.Guarded v A (insert y {h,x}) := by
    intro i
    apply pad_heads F.trial.nn (card_pair (F.off hx)) (guard i)
    intro q hq
    rcases mem_insert.mp hq with rfl|eq
    · exact blocked i
    rw [mem_singleton.mp eq]
    exact (F.oldPair i x hx y hy).trans (D.rise i)
  obtain ⟨old,price⟩ := F.cheap sub three
  have ph : Early.Guarded v O (O p) := fun i => F.toTwoLow.paid.efx i p
  have term := D.terminal F.trial.nn F.toTwoLow.paid S ph old pay start
  have slots := D.trident F.toTwoLow.paid (insert y {h,x})
  apply F.toTwoLow.high_trident term slots _ F.high (F.toTwoLow.P_heads t)
    (fun ne => (ne rfl).elim) (by simp) (fun _ => price)
  intro i l lt'
  rw [Function.update_of_ne lt']
  exact D.old_heads F.toTwoLow.paid ph old l lt' i

end FiveLow

#print axioms TwoLow.no_p_pad
#print axioms FiveLow.four_stop
#print axioms FiveLow.force_pair

end
end EFXNPlusFive.CommonTopMenu
