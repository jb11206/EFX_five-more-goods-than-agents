import EFXNPlusFive.CommonTopBridge
import EFXNPlusFive.CommonPrivate

/-!
# The actual outside mixed placement [1462]

The side X is outside both of the old t and m cones. An original strict
mixed buyer belongs to X when m is outside the t cone. Fix all other
slots and optimise over the *two* physical mixed tickets, with p last.
-/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk Clear Route)

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {B : I → Finset G}
  {rank : I → ℕ} {h u g c e x y z : G} {p t m i j r : I} {σ : Equiv.Perm I}

def Side (v : I → G → ℝ) (B : I → Finset G) (t m i : I) : Prop :=
  ¬ Walk (Arc v B) t i ∧ ¬ Walk (Arc v B) m i

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem Side.closed (hj : Side v B t m j) (path : Walk (Arc v B) i j) :
    Side v B t m i :=
  ⟨fun w => hj.1 (w.trans path),fun w => hj.2 (w.trans path)⟩

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem Side.not_t (hi : Side v B t m i) : i ≠ t := fun e => hi.1 (by rw [e])

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem Side.not_m (hi : Side v B t m i) : i ≠ m := fun e => hi.2 (by rw [e])

def Ticket (B : I → Finset G) (p : I) (u : G) (T : Finset G) : Prop :=
  ∃ c e, B p = {c,e} ∧ c ≠ e ∧ T = {c,u}

structure Outside (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (B : I → Finset G) (p t m : I) (h u g : G) : Prop extends
    TwoLow v C rank B p t m h u g where
  separation : ¬ Walk (Arc v B) t m

structure Remount (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (B : I → Finset G) (p t m : I) (h u g c e : G) (σ : Equiv.Perm I) : Prop
    extends Outside v C rank B p t m h u g where
  arms : B p = {c,e}
  distinctArms : c ≠ e
  chosen : Chosen v B p (Side v B t m) (Ticket B p u) {c,u} σ

namespace Outside
variable (s : Outside v C rank B p t m h u g)
include s

theorem root : Side v B t m p := by
  obtain ⟨pt,pm,_⟩ := CommonTopMenu.distinct s.paid
  exact ⟨fun path => pt.symm (s.psource.no_entry path),
    fun path => pm.symm (s.psource.no_entry path)⟩

theorem path (hi : Side v B t m i) : Walk (Arc v B) p i :=
  (s.origins i).resolve_right (fun w => w.elim hi.1 hi.2)

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] s in
theorem closed_price (out : ¬ Side v B t m i) (hj : Side v B t m j) :
    value v i (B j) ≤ value v i (B i) :=
  le_of_not_gt fun edge => out (hj.closed (.single edge))

theorem pure (hi : Side v B t m i) (ip : i ≠ p) :
    ∃ x, x ∉ C ∧ B i = {x} :=
  s.paid.bare i (by simp [ip,hi.not_t,hi.not_m])

theorem mixed_side (hc : c ∈ B p) (want : value v i (B i) < value v i {c,u}) :
    Side v B t m i := by
  have cap := s.highest.best i c ((s.paid.active p (by simp)).2 hc)
  have edge : Arc v B i m := by
    unfold Arc
    rw [s.topPair]
    exact want.trans_le (major_pair s.trial.nn s.hu cap)
  exact ⟨fun path => s.separation (path.tail edge),fun path => Quartet.no_loop s.trial.clear path edge⟩

theorem select (hc : c ∈ B p) (want : value v i (B i) < value v i {c,u}) :
    ∃ c e σ, Remount v C rank B p t m h u g c e σ := by
  have hi := s.mixed_side hc want
  have size : ((B p).erase c).card = 1 := by rw [card_erase_of_mem hc,s.pair]
  obtain ⟨e,he⟩ := card_eq_one.mp size
  have ce : c ≠ e := fun eq => notMem_erase c (B p) (by rw [he]; exact mem_singleton.mpr eq)
  have ok : Ticket B p u {c,u} := ⟨c,e,by rw [← he,insert_erase hc],ce,rfl⟩
  obtain ⟨σ,start⟩ := mount_of_path (X:=Side v B t m) s.trial.clear ok (s.path hi)
    (fun _ p' => hi.closed p') want
  obtain ⟨T,τ,best⟩ := choose_mount ⟨_,σ,start⟩
  obtain ⟨a,b,arms,ab,rfl⟩ := best.ok
  exact ⟨a,b,τ,s,arms,ab,best⟩

end Outside

namespace Remount
variable (s : Remount v C rank B p t m h u g c e σ)
include s

theorem carried : c ∈ B p := by rw [s.arms]; simp
theorem other : e ∈ B p := by rw [s.arms]; simp
theorem active (hx : x ∈ B p) : x ∈ C := (s.paid.active p (by simp)).2 hx
theorem at_u : u ∈ B m := by rw [s.topPair]; simp
theorem live_u : u ∈ C := (s.paid.active m (by simp)).2 s.at_u
theorem off_top (hx : x ∈ B p) : h ≠ x := fun eq =>
  (CommonTopMenu.distinct s.paid).2.1 (s.paid.unique p m x hx (eq ▸ s.at_m))
theorem off_u (hx : x ∈ B p) : x ≠ u := fun eq =>
  (CommonTopMenu.distinct s.paid).2.1 (s.paid.unique p m u (eq ▸ hx) s.at_u)
theorem off_g (hx : x ∈ B p) : x ≠ g := fun eq => s.spare.free p (eq ▸ hx)

theorem fix_t : σ t = t := s.chosen.fixed t (fun ht => ht.1 .refl)
theorem fix_m : σ m = m := s.chosen.fixed m (fun hm => hm.2 .refl)

theorem old (out : ¬ Side v B t m i) : seated B p {c,u} σ i = B i := by
  have ip : i ≠ p := fun eq => out (eq.symm ▸ s.root)
  simp [seated,swapIn,s.chosen.fixed _ out,ip]

theorem pure_slot (hr : Side v B t m r) (rp : σ r ≠ p) :
    ∃ x, x ∉ C ∧ seated B p {c,u} σ r = {x} := by
  obtain ⟨x,xc,he⟩ := s.pure (s.chosen.stays _ hr) rp
  exact ⟨x,xc,by rw [seated_off rp,he]⟩

theorem origin (hi : Side v B t m i) :
    ∃ r, Side v B t m r ∧
      (∀ j, Side v B t m j → value v j (seated B p {c,u} σ r) ≤ value v j (seated B p {c,u} σ j)) ∧
      Walk (OnSide (Side v B t m) (Arc v (seated B p {c,u} σ))) r i := by
  obtain ⟨r,src,path⟩ := Quartet.source_path s.chosen.clear i
  have xr := OnSide.backward path hi
  exact ⟨r,xr,fun j hj => le_of_not_gt fun h => src j ⟨hj,xr,h⟩,path⟩

/-- Both triangles of labels give the same physical partition. -/
theorem parts (orient : (z = e ∧ y = g) ∨ (z = g ∧ y = e)) :
    Parts C {c,u} (B t) {z,h,y} := by
  have H := s.pad_parts
  have E : insert u (B p) = {u,c,e} := by rw [s.arms]
  rw [E] at H
  have ce := s.distinctArms
  have eu := s.off_u s.other
  have ch := s.off_top s.carried
  have cg := s.off_g s.carried
  have uh := s.hu
  have ug : u ≠ g := fun eq => s.spare.free m (eq ▸ s.at_u)
  have coll : ({z,h,y} : Finset G) = {e,h,g} := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    ext a; simp only [mem_insert,mem_singleton]; tauto
  rw [coll]
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    rw [H.cover]
    simp only [mem_insert,mem_singleton]
    tauto
  · intro x hx
    exact H.pt _ (by simp only [mem_insert,mem_singleton] at hx ⊢; tauto)
  · intro x hx
    rcases mem_insert.mp hx with e1|e1
    · rw [e1];simp [ce,ch.symm,cg]
    rw [mem_singleton.mp e1];simp [eu.symm,uh.symm,ug]
  · intro x hx h'
    rcases mem_insert.mp h' with xe|hh
    · exact H.pt x (by simp [xe]) hx
    exact H.th x hx hh

theorem positive (ip : i ≠ p)
    (want : value v i (B i) < value v i {h,g})
    (pay : value v i {h,g} ≤ value v i (seated B p {c,u} σ i)) :
    σ p ≠ p := by
  have moved : σ i ≠ i := by
    intro eq
    have ne : σ i ≠ p := fun e' => ip (eq.symm.trans e')
    rw [seated_off ne,eq] at pay
    exact not_lt_of_ge pay want
  exact (s.chosen.chain s.trial.clear ip moved).1

theorem private_price (positive : σ p ≠ p) (i : I) (ip : i ≠ p) :
    value v i (B (σ p)) ≤ value v i (B i) :=
  s.chosen.private_first s.trial.clear s.root (fun _ _ hj path => hj.closed path)
    (fun _ hi => s.path hi) positive i ip

end Remount

#print axioms Outside.select
#print axioms Remount.private_price
end EFXNPlusFive.CommonOutside
