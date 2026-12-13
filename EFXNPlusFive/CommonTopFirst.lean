import EFXNPlusFive.CommonTopPool

/-! The old h-pad is paid once it is released. The forced new pair
cannot come from P or a bare source: the only possible source is
the assigned low triple. This leaves exactly four low labels free. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {s : I} {Q J : Finset G} {q y w l : G}

def HomeGuard (v : I → G → ℝ) (O : I → Finset G) (t : I) (Q : Finset G) : Prop :=
  ∀ i, Home v O t i → value v i Q ≤ value v i (O i)

def Seen (v : I → G → ℝ) (O : I → Finset G) (Q : Finset G) : Prop :=
  ∃ i, value v i (O i) ≤ value v i Q

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem Seen.up (nn : ∀ i g, 0 ≤ v i g) (seen : Seen v O J) (sub : J ⊆ Q) :
    Seen v O Q := by
  obtain ⟨i,hi⟩ := seen
  exact ⟨i,hi.trans (mono_value nn _ sub)⟩

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem HomeGuard.source (same : Still v O t A) (src : OuterSource v O t A s)
    (guard : HomeGuard v O t Q) (eq : A s = Q) : Whole v A Q := by
  rw [← eq]
  apply src.release
  intro i hi
  rw [eq,same i hi]; exact guard i hi

omit [Fintype G] in
theorem Pose.house (D : Pose v O p t m P H A σ)
    (base : Selected v C rank {p,t,m} O) (S : Patch C P Q H)
    (payP : Early.Guarded v O P) (payQ : Early.Guarded v O Q)
    (payH : Early.Guarded v O H) : HomeGuard v O t Q := by
  intro i hi
  simpa only [D.home i hi] using D.forbid_home base S payP payQ payH i hi

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem HomeGuard.at_home (guard : HomeGuard v O t P) (same : Still v O t A) :
    ∀ i, Home v O t i → value v i P ≤ value v i (A i) :=
  fun i hi => by rw [same i hi];exact guard i hi

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem HomeGuard.member (guard : HomeGuard v O t P) (i : I) (hi : Home v O t i)
    (strict : value v i (O i) < value v i P) : False := (guard i hi).not_gt strict

namespace FiveLow
variable (F : FiveLow v C rank O p t m h u g)
include F

theorem move_pair (D : Pose v O p t m (O p) J A σ)
    (S : Parts C (O p) (insert x {h,y}) J)
    (hx : x ∈ insert u (insert g (O t))) (hy : y ∈ insert u (insert g (O t)))
    (xy : x ≠ y) (sub : J ⊆ insert u (insert g (O t))) (three : J.card = 3)
    (seen : Seen v O {h,x}) (guard : Whole v A {h,x}) :
    ∃ B τ, Pose v O p t m (O p) {h,y} B τ ∧ Rise v A B ∧
      Seen v O J ∧ HomeGuard v O t {h,y} := by
  have fresh : x ∉ ({h,y} : Finset G) := by simp [(F.off hx).symm,xy]
  have rest : Parts C (O p) (insert y {h,x}) J := by
    have eq : (insert x {h,y} : Finset G) = insert y {h,x} := by
      ext z
      simp only [mem_insert,mem_singleton]
      tauto
    rwa [← eq]
  have ph : Early.Guarded v O (O p) := fun i => F.toTwoLow.paid.efx i p
  obtain ⟨jh,jt⟩ := F.cheap sub three
  have Z := S.into F.pair.ge (card_pair (F.off hy)).ge (by omega) (subset_insert x {h,y})
  have home := D.house F.trial.toSelected Z ph (F.h_guard hy) jh
  obtain ⟨s,k,B,src,_,_,step⟩ := launch D.clear (home.at_home D.home)
    (F.force_pair D rest hx hy sub three seen guard)
  by_cases sp : σ s = p
  · obtain ⟨τ,pose⟩ := D.shift_left sp step
    exact (F.toTwoLow.no_p_pad pose (S.back fresh) (F.h_guard hy) jh
      (Heads.raise (F.h_head hy) F.high) jt
      (F.toTwoLow.p_pad pose.rise (F.off hx) (guard.up step.better.rise))).elim
  by_cases sm : σ s = m
  · obtain ⟨τ,pose⟩ := D.shift_right F.toTwoLow.paid sm step
    have cost := D.rise s
    rw [D.right F.toTwoLow.paid sm] at cost
    exact ⟨B,τ,pose,step.better.rise,⟨s,cost⟩,home⟩
  obtain ⟨q,d,e,r,_,_,term,tri,old⟩ :=
    D.bare_terminal F.trial.nn F.toTwoLow.paid S fresh ph jh (F.h_guard hy) src sp sm step
  exact (F.toTwoLow.high_trident term tri.swap old F.high (F.toTwoLow.P_heads t)
    (fun _ => F.h_head hy) (by simp) (fun _ => jt)).elim

end FiveLow

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem five (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) : FiveLow v C rank O p t m h u g := by
  obtain ⟨old,high,pairs,_⟩ := L.high_start msrc hz bid mk
  exact ⟨L,high.le,old,fun a ha b hb => (pairs a ha b hb).le⟩

theorem five_card : (insert u (insert g (O t))).card = 5 := by
  have ug : u ≠ g := fun e => L.spare.free m (e ▸ L.at_u)
  rw [card_insert_of_notMem (show u ∉ insert g (O t) by simp [ug,L.off_u]),
    card_insert_of_notMem (L.spare.free t),L.triple]

theorem five_parts (hx : x ∈ insert u (insert g (O t))) :
    Parts C (O p) ((insert u (insert g (O t))).erase x) {h,x} := by
  have ph : h ∉ O p := fun hp => (distinct L.paid).2.1 (L.paid.unique _ _ h hp L.at_m)
  have pu (y) (hy : y ∈ O p) (ly : y ∈ insert u (insert g (O t))) : False := by
    simp only [mem_insert] at ly
    rcases ly with rfl|rfl|ht
    · exact (distinct L.paid).2.1 (L.paid.unique _ _ _ hy L.at_u)
    · exact L.spare.free p hy
    exact (distinct L.paid).1 (L.paid.unique _ _ _ hy ht)
  refine ⟨?_,fun y hp hy => pu y hp (mem_erase.mp hy).2,?_,?_⟩
  · intro y
    have s := L.pad_parts.cover y
    simp only [mem_insert,mem_singleton] at s
    rw [s]
    simp only [mem_erase,mem_insert,mem_singleton]
    simp only [mem_insert] at hx
    by_cases e : y = x <;> simp [e] <;> tauto
  · intro y hp hy
    rcases mem_insert.mp hy with e|he
    · exact ph (e ▸ hp)
    exact pu y hp ((mem_singleton.mp he) ▸ hx)
  intro y hy hh
  obtain ⟨ne,old⟩ := mem_erase.mp hy
  rcases mem_insert.mp hh with eq|eq
  · rw [eq] at old
    simp [L.hu,L.hg,L.off_h] at old
  exact ne (mem_singleton.mp eq)

theorem first_four (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) :
    ∃ B τ, Pose v O p t m (O p) {h,z} B τ ∧
      Seen v O ((insert u (insert g (O t))).erase z) ∧ HomeGuard v O t {h,z} := by
  have F := L.five msrc hz bid mk
  have no : ¬ Home v O t k := fun path =>
    (L.alternate_shut (L.first_cut (L.mixed_if_source msrc)).2.2 hz k path).not_gt bid
  obtain ⟨A,sc⟩ := give L.original.clear (old_path mk no) no bid
  obtain ⟨σ,D⟩ := L.original.shift_right L.paid rfl sc
  have S := L.alternate_parts hz
  rw [L.topPair,show insert z ({h,u} : Finset G) = insert u {h,z} by
    ext y;simp only [mem_insert,mem_singleton];tauto] at S
  have hu : Whole v O {h,u} := by rw [← L.topPair];exact msrc
  have seen : Seen v O {h,u} := ⟨m,by rw [L.topPair]⟩
  have three : (insert g ((O t).erase z)).card = 3 := by
    rw [card_insert_of_notMem (fun hg => L.spare.free t (mem_erase.mp hg).2),
      card_erase_of_mem hz,L.triple]
  have sub := insert_subset_insert g (erase_subset z (O t))
  obtain ⟨B,τ,pose,_,adm,home⟩ := F.move_pair D S (mem_insert_self _ _)
    (by simp [hz]) (fun eq => L.off_u (eq.symm ▸ hz))
    (sub.trans (subset_insert u _)) three seen (hu.up sc.better.rise)
  have gz : g ≠ z := fun e => L.spare.free t (e.symm ▸ hz)
  have inside : insert g ((O t).erase z) ⊆ (insert u (insert g (O t))).erase z := by
    intro y hy
    refine mem_erase.mpr ⟨?_,mem_insert_of_mem (sub hy)⟩
    rcases mem_insert.mp hy with e|e
    · exact e ▸ gz
    exact (mem_erase.mp e).1
  exact ⟨B,τ,pose,adm.up L.trial.nn inside,home⟩

end TwoLow

#print axioms FiveLow.move_pair
#print axioms TwoLow.first_four

end
end EFXNPlusFive.CommonTopMenu
