import EFXNPlusFive.CommonRivalPadded
import EFXNPlusFive.CommonRivalBoundary

/-! Shift an actual bare source to the requested high pair. The old
holder of its released singleton is tracked even if the crossed triple
itself moves along the path. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W V : I → Finset G} {C P T M J K U D N : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d l : I} {σ τ ρ : Equiv.Perm I}

variable {α f : G} {n : I}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem Switch.real_piece (turn : R0.Switch V ρ d) (os : OffThree p t m s) :
    V s = {b,x,g} ∨ ∃ α, α ∉ C ∧ V s = {α} := by
  by_cases hit : ρ s=p
  · exact .inl (turn.pose.left hit)
  have st : ρ s ≠ t := fun eq => os.2 (ρ.injective (eq.trans turn.pose.frozen.hole.symm))
  have sm : ρ s ≠ m := fun eq =>
    os.1.2 (ρ.injective (eq.trans (turn.pose.frozen _ R0.inside).symm))
  obtain ⟨f,fc,bare⟩ := R0.paid.bare (ρ s) (by simp [hit,st,sm])
  exact .inr ⟨f,fc,(turn.pose.aside hit sm).trans bare⟩

theorem Switch.real_bare (turn : R0.Switch V ρ d) (os : OffThree p t m s) (bare : V s = {α}) :
    α ∉ C := by
  rcases Switch.real_piece R0 turn os with eq|⟨f,fc,b⟩
  · have sz := R0.j_size
    rw [←eq,bare,card_singleton] at sz
    contradiction
  rwa [singleton_inj.mp (bare.symm.trans b)]

theorem Switch.high_move (turn : R0.Switch V ρ d)
    (os : OffThree p t m s) (bare : V s = {α})
    (path : Walk (OnSide (OffThree p t m) (Arc v V)) s n)
    (eq : ({z,y} : Finset G) = {f,e}) (bid : value v n (V n) ≤ value v n {h,f}) :
    ∃ W, ThreeRack v h {b,x,g} p t m {α,e,w,a,u} W ∧
      (∀ i, value v i (V i) ≤ value v i (W i)) ∧
      (∀ i, OffThree p t m i → W i ⊆ C → W i = {b,x,g} ∨ W i = {h,f}) := by
  have rack := Switch.z_rack R0 turn
  have af := rack.free s os.1 os.2 α (by rw [bare];simp)
  have fe : f ≠ e := by
    intro h
    have sz := congrArg Finset.card eq
    rw [card_pair R0.zy,h,insert_eq_of_mem (mem_singleton_self _),card_singleton] at sz
    contradiction
  have high : ({h,z,y} : Finset G) = {h,f,e} := congrArg (insert h) eq
  have ft : f ∈ O t := by
    have pick := show f ∈ ({z,y} : Finset G) by rw [eq];simp
    rcases mem_insert.mp pick with rfl|fy
    · exact R0.zt
    exact (mem_singleton.mp fy).symm ▸ R0.yt
  have na : α ∉ ({h,f,e} : Finset G) :=
    fun yes => af ((R0.mixed_parts.cover _).mpr (.inr (.inr (by rwa [high]))))
  have forbid (i : G) (ih : i ∈ ({h,f} : Finset G)) :
      i ∉ ({α,e,w,a,u} : Finset G) := by
    have ie : i ≠ e := by
      have eh : h ≠ e := by
        have et : e ∈ ({z,y} : Finset G) := by rw [eq];simp
        rcases mem_insert.mp et with eq'|eq'
        · rw [eq'];exact R0.hz_ne R0.zt
        rw [mem_singleton.mp eq'];exact R0.hz_ne R0.yt
      exact fun he => (show e ∉ ({h,f} : Finset G) by simp [eh.symm,fe.symm]) (he ▸ ih)
    have big : i ∈ ({h,f,e} : Finset G) := (show ({h,f} : Finset G) ⊆ {h,f,e} by simp) ih
    have old : i ∈ ({h,z,y} : Finset G) := by rwa [high]
    intro mem
    rcases mem_insert.mp mem with ia|mem
    · exact na (ia ▸ big)
    rcases mem_insert.mp mem with ie'|mem
    · exact ie ie'
    rcases mem_insert.mp mem with iw|iau
    · exact R0.mixed_parts.th i (mem_singleton.mpr iw) old
    exact R0.mixed_parts.ph i iau old
  obtain ⟨π,fp,fm,ft',_,gain,_⟩ := z_path os (Switch.original_clear R0 turn) path bid
  let Y : Finset G := {h,f}
  have reg : Regular v (fun i => v i h) {b,x,g} Y :=
    .inr (.inr ⟨_,_,rfl,fun _ => le_rfl,fun n => R0.highest.best n _ (R0.tc ft)⟩)
  refine ⟨_,rack.switch os π fp fm ft' Y _ ?_ forbid reg (fun i _ => gain i),gain,?_⟩
  · intro c
    rw [bare,R0.mixed_parts.cover,high]
    simp only [Y,mem_insert,mem_singleton]
    tauto
  intro i oi hC
  by_cases hit : π i=s
  · exact .inr (by simp [switched,hit,Y])
  have oi' : OffThree p t m (π i) :=
    ⟨⟨fun e => oi.1.1 (π.injective (e.trans fp.symm)),fun e => oi.1.2 (π.injective (e.trans fm.symm))⟩,
      fun e => oi.2 (π.injective (e.trans ft'.symm))⟩
  simp only [switched,ite_eq_right hit] at hC ⊢
  rcases Switch.real_piece R0 turn oi' with eq'|⟨q,qc,eq'⟩
  · exact .inl eq'
  exact (qc (hC (by rw [eq'];simp))).elim

theorem Switch.pad_parts (turn : R0.Switch V ρ d) (os : OffThree p t m s)
    (bare : V s = {α}) (eq : ({z,y} : Finset G) = {f,e}) :
    Parts ({α,e,w,a,u} : Finset G) {α,e} {w} {a,u} ∧
    Parts ({α,e,w,a,u} : Finset G) {w,e} {α} {a,u} ∧ e ∈ C := by
  have af := (Switch.z_rack R0 turn).free s os.1 os.2 α (by rw [bare];simp)
  have eb : e ∈ ({z,y} : Finset G) := by rw [eq];simp
  have et : e ∈ O t := by
    rcases mem_insert.mp eb with he|he
    · exact he.symm ▸ R0.zt
    exact (mem_singleton.mp he).symm ▸ R0.yt
  have eh : e ∈ ({h,z,y} : Finset G) := mem_insert_of_mem eb
  have na : α ∉ ({a,u} : Finset G) := fun yes => af ((R0.mixed_parts.cover _).mpr (.inl yes))
  have nw : w ∉ ({a,u} : Finset G) := fun yes => R0.mixed_parts.pt w yes (by simp)
  have ne : e ∉ ({a,u} : Finset G) := fun yes => R0.mixed_parts.ph _ yes eh
  have ew : e ≠ w := fun eq => R0.mixed_parts.th e (mem_singleton.mpr eq) eh
  have aw : α ≠ w := fun eq => af (mem_insert.mpr (.inl eq))
  have ae : α ≠ e := fun eq => af ((R0.mixed_parts.cover _).mpr (.inr (.inr (eq.symm ▸ eh))))
  refine ⟨⟨?_,?_,?_,fun k h => by rwa [mem_singleton.mp h]⟩,
    ⟨?_,?_,?_,fun k h => by rwa [mem_singleton.mp h]⟩,R0.tc et⟩
  · intro k;simp only [mem_insert,mem_singleton];tauto
  · intro k hk kw;rw [mem_singleton.mp kw] at hk;simp [aw.symm,ew.symm] at hk
  · intro k hk;rcases mem_insert.mp hk with h'|h'
    · rw [h'];exact na
    rw [mem_singleton.mp h'];exact ne
  · intro k;simp only [mem_insert,mem_singleton];tauto
  · intro k hk ka;rw [mem_singleton.mp ka] at hk;simp [aw,ae] at hk
  intro k hk;rcases mem_insert.mp hk with h'|h'
  · rw [h'];exact nw
  rw [mem_singleton.mp h'];exact ne

end Rivals
#print axioms Rivals.Switch.high_move
end
end EFXNPlusFive.CommonTopMenu

