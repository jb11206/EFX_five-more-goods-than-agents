import EFXNPlusFive.CommonTopFirst

/-! A maximal physical four-low state replaces the enumeration of
successive h-pads. No virtual candidate is assumed to be installed:
every successful transition increases a sum of actual receipts. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B E : I → Finset G} {s : I} {Q J : Finset G} {q y w l : G}

structure Window (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (h u g z x : G) (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m (O p) {h,x} A σ
  arm : x ∈ O t
  reach : Seen v O ((insert u (insert g (O t))).erase x)
  hhome : HomeGuard v O t {h,x}
  history : x = z ∨ Whole v A {h,z}

def HasWindow (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (h u g z : G) (A : I → Finset G) : Prop :=
  ∃ x σ, Window v O p t m h u g z x A σ

def LastWindow (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (h u g z : G) (A : I → Finset G) : Prop :=
  ∀ B, HasWindow v O p t m h u g z B → Rise v A B →
    (∃ i, value v i (A i) < value v i (B i)) → False

theorem last_window (start : ∃ A, HasWindow v O p t m h u g z A) :
    ∃ A x σ, Window v O p t m h u g z x A σ ∧ LastWindow v O p t m h u g z A := by
  classical
  let W := univ.filter (HasWindow v O p t m h u g z)
  obtain ⟨A,hA⟩ := start
  have aw : A ∈ W := mem_filter.mpr ⟨mem_univ _,hA⟩
  obtain ⟨B,hB,top⟩ := exists_max_image W (fun B => ∑ i, value v i (B i)) ⟨A,aw⟩
  obtain ⟨x,σ,hx⟩ := (mem_filter.mp hB).2
  refine ⟨B,x,σ,hx,?_⟩
  intro E hE rise strict
  obtain ⟨i,hi⟩ := strict
  exact (top E (mem_filter.mpr ⟨mem_univ _,hE⟩)).not_gt
    (sum_lt_sum (fun j _ => rise j) ⟨i,mem_univ _,hi⟩)

namespace Window
variable (D : Window v O p t m h u g z x A σ)
include D

omit [Fintype I] [Fintype G] in
theorem low : x ∈ insert u (insert g (O t)) := by simp [D.arm]

theorem cut (F : FiveLow v C rank O p t m h u g) :
    ∃ y J, y ∈ insert u (insert g (O t)) ∧ y ≠ x ∧ y ∉ J ∧
      J ⊆ insert u (insert g (O t)) ∧ J.card = 3 ∧
      Parts C (O p) (insert y J) {h,x} ∧ ¬ Whole v A J := by
  let U := insert u (insert g (O t))
  have bad := F.four_stop D.state (F.toTwoLow.five_parts D.low) D.low D.reach
  unfold Early.Guarded at bad
  push Not at bad
  obtain ⟨i,y,hy,buy⟩ := bad
  have s := F.toTwoLow.five_parts D.low
  change Parts C (O p) (U.erase x) {h,x} at s
  have h4 : (U.erase x).card = 4 := by
    rw [card_erase_of_mem D.low,F.toTwoLow.five_card]
  exact ⟨y,(U.erase x).erase y,(mem_erase.mp hy).2,(mem_erase.mp hy).1,
    notMem_erase _ _,(erase_subset _ _).trans (erase_subset _ _),
    by rw [card_erase_of_mem hy,h4],by rwa [insert_erase hy],
    fun guard => (guard i).not_gt buy⟩

/-- If a strict low triple is supplied by h+x, then the new mixed
pair would be forced from the old triple. Its pad must belong to T:
u was paid already, and g would contradict a home demand. -/
theorem no_rotation (F : FiveLow v C rank O p t m h u g) (msrc : Source v O m)
    (last : LastWindow v O p t m h u g z A)
    (hy : y ∈ insert u (insert g (O t))) (yx : y ≠ x) (fresh : y ∉ J)
    (sub : J ⊆ insert u (insert g (O t))) (three : J.card = 3)
    (S : Parts C (O p) (insert y J) {h,x})
    (src : OuterSource v O t A s) (sm : σ s = m)
    (step : Slide v O t A B s J) : False := by
  have U := F.toTwoLow.paid
  have hs := D.state.right U sm
  have seen : Seen v O {h,x} := ⟨s,by rw [← hs];exact D.state.rise s⟩
  have guard := (D.hhome.source D.state.home src hs).up step.better.rise
  obtain ⟨τ,new⟩ := D.state.shift_right U sm step
  have next := S.release fresh
  have forced := F.force_pair new next D.low hy sub three seen guard
  have rearrange : Parts C (O p) (insert x {h,y}) J := by
    rw [show insert x ({h,y} : Finset G) = insert y {h,x} by
      ext q;simp only [mem_insert,mem_singleton];tauto]
    exact next
  obtain ⟨E,ρ,ready,rise,adm,home⟩ :=
    F.move_pair new rearrange D.low hy yx.symm sub three seen guard
  have yt : y ∈ O t := by
    simp only [mem_insert] at hy
    rcases hy with eq|eq|ht
    · rw [eq] at forced
      have paid : Whole v O {h,u} := by rw [← F.topPair];exact msrc
      exact (forced (paid.up new.rise)).elim
    · rw [eq] at home
      obtain ⟨i,path,bid⟩ := F.toTwoLow.buyer
      exact (home.member i path bid).elim
    exact ht
  have up := step.better.rise.trans rise
  have hz : Whole v E {h,z} := by
    rcases D.history with eq|old
    · rw [← eq];exact guard.up rise
    exact old.up up
  have included : J ⊆ (insert u (insert g (O t))).erase y :=
    fun a ha => mem_erase.mpr ⟨fun e => fresh (e ▸ ha),sub ha⟩
  obtain ⟨i,hi⟩ := step.improved
  exact last E ⟨y,ρ,ready,yt,adm.up F.trial.nn included,home,Or.inr hz⟩ up
    ⟨i,hi.trans_le (rise i)⟩

end Window

/-- The physical form of the first forced departure. Packet P has
been released; J is actually installed, not also free. -/
structure Departure (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (h u g z x y : G) (J : Finset G)
    (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m J {h,x} A σ
  xt : x ∈ O t
  yu : y ∈ insert u (insert g (O t))
  yx : y ≠ x
  fresh : y ∉ O p
  low : J ⊆ insert u (insert g (O t))
  three : J.card = 3
  physical : Parts C J (insert y (O p)) {h,x}
  hhome : HomeGuard v O t {h,x}
  jhome : HomeGuard v O t J
  history : x = z ∨ Whole v A {h,z}

namespace Window
variable (D : Window v O p t m h u g z x A σ)
include D

theorem depart (F : FiveLow v C rank O p t m h u g) (msrc : Source v O m)
    (last : LastWindow v O p t m h u g z A) :
    ∃ y J B τ, Departure v C O p t m h u g z x y J B τ := by
  obtain ⟨y,J,hy,yx,fresh,sub,three,S,bad⟩ := D.cut F
  have ph : Early.Guarded v O (O p) := fun i => F.toTwoLow.paid.efx i p
  obtain ⟨jh,jt⟩ := F.cheap sub three
  have Z := S.into F.pair.ge (by rw [three]; decide : 2 ≤ J.card)
    (card_pair (F.off D.low)).ge (subset_insert y J)
  have home := D.state.house F.trial.toSelected Z ph jh (F.h_guard D.low)
  obtain ⟨s,k,B,src,_,_,step⟩ := launch D.state.clear (home.at_home D.state.home) bad
  by_cases sp : σ s = p
  · obtain ⟨τ,pose⟩ := D.state.shift_left sp step
    exact ⟨y,J,B,τ,pose,D.arm,hy,yx,fun hp => S.pt y hp (mem_insert_self _ _),
      sub,three,S.back fresh,D.hhome,home,D.history.imp_right (fun h' => h'.up step.better.rise)⟩
  by_cases sm : σ s = m
  · exact (D.no_rotation F msrc last hy yx fresh sub three S src sm step).elim
  obtain ⟨q,d,e,r,_,_,term,tri,old⟩ := D.state.bare_terminal
    F.trial.nn F.toTwoLow.paid S fresh ph (F.h_guard D.low) jh src sp sm step
  exact (F.toTwoLow.high_trident term tri old F.high (F.toTwoLow.P_heads t)
    (fun _ => F.h_head D.low) (by simp) (fun _ => jt)).elim

end Window

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem departure (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) :
    ∃ x y J B τ, Departure v C O p t m h u g z x y J B τ := by
  obtain ⟨A,σ,start,seen,home⟩ := L.first_four msrc hz bid mk
  have valid : HasWindow v O p t m h u g z A := ⟨z,σ,start,hz,seen,home,Or.inl rfl⟩
  obtain ⟨B,x,τ,D,last⟩ := last_window ⟨A,valid⟩
  exact ⟨x,D.depart (L.five msrc hz bid mk) msrc last⟩

end TwoLow

#print axioms Window.no_rotation
#print axioms TwoLow.departure

end
end EFXNPlusFive.CommonTopMenu
