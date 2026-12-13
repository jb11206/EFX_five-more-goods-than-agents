import EFXNPlusFive.CommonSmallLead
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l n o : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d α β γ δ θ : G} {Y : Finset I}


namespace SmallArms

end SmallArms
open SmallArms

namespace SwapTable
variable (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
include s

theorem s_ga : g ≠ a := fun e => s.toTwoLow.spare.free p (e.symm ▸ s.ap)
theorem s_ax : a ≠ x := fun e => (distinct s.paid).1
  (s.paid.unique p t _ s.ap (e.symm ▸ s.label))
theorem s_ab : a ≠ b := by
  intro eq
  have sz := s.pair
  rw [s.ab,eq,insert_eq_of_mem (mem_singleton_self _),card_singleton] at sz
  contradiction

theorem small_stock :
    ({u,y} : Finset G) ⊆ C ∧
    ({a,g,h,b,x} : Finset G) ⊆ C ∧
    Disjoint ({u,y} : Finset G) {a,g,h,b,x} ∧
    Disjoint ({a,g} : Finset G) {h,b,x} := by
  have gc := s.toTwoLow.spare.mem
  have ug : u ≠ g := fun e => s.toTwoLow.spare.free m (e ▸ s.toTwoLow.at_u)
  have ub : u ≠ b := fun e => (distinct s.paid).2.1
    (s.paid.unique p m _ s.bp (e ▸ s.toTwoLow.at_u))
  have ux : u ≠ x := fun e => (distinct s.paid).2.2
    (s.paid.unique t m _ s.label (e ▸ s.toTwoLow.at_u))
  have yg : y ≠ g := fun e => s.toTwoLow.spare.free t (e ▸ s.yt)
  have yb : y ≠ b := fun e => (distinct s.paid).1
    (s.paid.unique p t _ s.bp (e ▸ s.yt))
  have yx := (mem_erase.mp s.ye).1
  have gb : g ≠ b := fun e => s.toTwoLow.spare.free p (e.symm ▸ s.bp)
  have gx : g ≠ x := fun e => s.toTwoLow.spare.free t (e.symm ▸ s.label)
  refine ⟨by simp [insert_subset,s.uc,s.yc],
    insert_subset s.ac (insert_subset gc (insert_subset s.highest.label
      (insert_subset s.s_bc (singleton_subset_iff.mpr s.s_xc)))),?_,?_⟩
  · exact disjoint_insert_left.mpr
      ⟨by simp [s.ua,ug,s.toTwoLow.hu.symm,ub,ux],
       disjoint_singleton_left.mpr (by simp [s.ay.symm,yg,s.hy.symm,yb,yx])⟩
  exact disjoint_insert_left.mpr
    ⟨by simp [s.ha.symm,s.s_ab,s.s_ax],
     disjoint_singleton_left.mpr (by simp [s.toTwoLow.hg.symm,gb,gx])⟩

theorem outside_menu (jp : ¬ Home v O p j) (ask : value v j (O j) < value v j {a,g})
    (nA : Lead v O C p t m n j γ) (tp : value v t (O t) < v t γ)
    (qt : PrivateAt v O t γ) (rU : Lead v O C p t m r i β)
    (buy : value v i (O i) < value v i {u,y})
    (pb : value v p (O p) < v p β) (qp : PrivateAt v O p β) : False := by
  obtain ⟨uc,core,sep,safe⟩ := s.small_stock
  have dis : β ≠ γ := fun e => pb.not_ge (e.symm ▸ qt p (distinct s.paid).1)
  have pr : Home v O p r := .single (by simpa only [Arrow,rU.bare,value,sum_singleton] using pb)
  obtain ⟨W,P,still⟩ := (initial s.paid).send s.trial.clear rU.path rU.clear (fun _ _ => rfl)
    rU.bare rU.ext buy.le (card_pair s.uy) uc uc core sep
  have arm : ({a,g} : Finset G) ⊆ C := by simp [insert_subset,s.ac,s.toTwoLow.spare.mem]
  have quiet (l) (hl : Corridor v O n j l) : W l = O l :=
    still l (fun hit => jp ((pr.trans hit.1).trans hl.2))
  have pay : Disjoint ({a,g} : Finset G) {β,h,b,x} := by
    apply disjoint_insert_right.mpr
    exact ⟨fun e => rU.ext (arm e),safe⟩
  obtain ⟨V,R,_⟩ := P.send s.trial.clear nA.path nA.clear quiet nA.bare nA.ext ask.le
    (card_pair s.s_ga.symm) arm (by simp [insert_subset])
    (insert_subset (by simp) (insert_subset (by simp) (by simp [insert_subset]))) pay
  exact s.duo_exit R rU.ext nA.ext dis (by simp) (by simp) (by simp) (by simp) (by simp)
    ((s.paid.paid p h s.highest.label).trans pb.le) tp.le qp qt

/-- Removing one of {a,g} for the exterior pair leaves the other
for a disjoint high ticket which can be delivered down the old A path. -/
theorem opposite (eq : e ∈ ({a,g} : Finset G)) :
    ∃ d ∈ ({a,g} : Finset G), e ≠ d ∧ h ≠ d ∧ d ≠ b ∧
      ∀ j, value v j {a,g} ≤ value v j {h,d} := by
  rcases mem_insert.mp eq with rfl|ag
  · exact ⟨g,by simp,s.s_ga.symm,s.toTwoLow.hg,
      fun he => s.toTwoLow.spare.free p (he.symm ▸ s.bp),
      fun j => major_pair s.trial.nn s.toTwoLow.hg (s.highest.best j _ s.ac)⟩
  rw [mem_singleton.mp ag]
  refine ⟨a,by simp,s.s_ga,s.ha,s.s_ab,fun j => ?_⟩
  rw [pair_comm a g]
  exact major_pair s.trial.nn s.ha (s.highest.best j _ s.toTwoLow.spare.mem)

theorem companion_stock (ec : e ∈ ({a,g} : Finset G)) (dc : d ∈ ({a,g} : Finset G))
    (ed : e ≠ d) :
    e ≠ w ∧ ({e,w} : Finset G) ⊆ C ∧
      ({u,y,h,b,x,d} : Finset G) ⊆ C ∧
      Disjoint ({e,w} : Finset G) {u,y,h,b,x,d} ∧
      Disjoint ({u,y} : Finset G) {h,b,x,d} := by
  obtain ⟨uc,core,sep,safe⟩ := s.small_stock
  have dw : ({a,g} : Finset G) ⊆ {a,g,h,b,x} := by simp [insert_subset]
  have wu : w ≠ u := s.rev.uy.symm
  have wb : w ≠ b := fun e => (distinct s.paid).1
    (s.paid.unique p t _ s.bp (e ▸ s.wt))
  have wx := (mem_erase.mp s.we).1
  have wa : w ∉ ({a,g} : Finset G) := by
    have wg : w ≠ g := fun e => s.toTwoLow.spare.free t (e ▸ s.wt)
    simp [s.rev.ay.symm,wg]
  have wd : w ≠ d := fun e' => wa (e'.symm ▸ dc)
  have eu : e ∉ ({u,y} : Finset G) := disjoint_right.mp sep (dw ec)
  have eh : e ∉ ({h,b,x} : Finset G) := disjoint_left.mp safe ec
  have cut : ({h,b,x,d} : Finset G) ⊆ {a,g,h,b,x} := by
    exact insert_subset (by simp) (insert_subset (by simp) (insert_subset (by simp) (singleton_subset_iff.mpr (dw dc))))
  refine ⟨fun eq => wa (eq ▸ ec),by simp [insert_subset,core (dw ec),s.wc],?_,?_,
    Disjoint.mono_right cut sep⟩
  · exact insert_subset s.uc (insert_subset s.yc (cut.trans core))
  apply disjoint_insert_left.mpr
  refine ⟨?_,disjoint_singleton_left.mpr (by simp [wu,s.yw.symm,s.rev.hy.symm,wb,wx,wd])⟩
  simp only [mem_insert,mem_singleton] at eu eh ⊢
  tauto

end SwapTable
#print axioms SwapTable.outside_menu
#print axioms SwapTable.companion_stock
end EFXNPlusFive.CommonTopMenu
