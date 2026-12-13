import EFXNPlusFive.CommonTopSpoke

/-! Closing a paid loose triple. The b+g residual is a real four-pad
pool; the missing u is never discarded as a fictitious pad. -/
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


namespace Compass
variable (E : Compass v C rank O p t m h u g z a b)
include E

theorem pair_exit (R : Palette (O t) b x y c d) (db : d = b)
    (D : Spoke v C O p t m {h,x} (Free u {b,g} (insert c {a,y})) {b,g} A σ)
    (yt : y ∈ O t) (yz : y ≠ z)
    (screen : Screen v O t h b z x A)
    (ay : Whole v A {a,y}) (guard : Early.Guarded v A (insert c {a,y})) : False := by
  have low := D.over E (by simp) (Free.sub ..) (insert_size (E.pad_a R.ym) c) guard
  have high := E.switch_price R db low
  have xz : x ≠ z := fun eq => high.not_ge (eq ▸ E.a_big.le)
  have tt := R.unpad E.off_b db
  have cz : c = z := by
    have loc := E.zt
    rw [tt] at loc
    simp only [mem_insert,mem_singleton] at loc
    exact ((loc.resolve_left xz.symm).resolve_left yz.symm).symm
  have parts : Parts C {b,g} {a,z,y,u} {h,x} := by
    have v' := D.parts.reverse
    rw [E.pair_free,cz,show insert u (insert z ({a,y} : Finset G)) = {a,z,y,u} by
      ext l;simp only [mem_insert,mem_singleton];tauto] at v'
    exact v'
  rw [cz,pair_comm y z] at tt
  exact (show FixedPair v C O p t m h u g z a b x y A _ from
    ⟨E.toTwoLow.swap_pose E.msrc D.state,parts,tt,D.jhome,D.phome,
      screen.marked.resolve_left xz,ay,screen.cross y yt R.xy.symm⟩).impossible E high.le

theorem y_cover (R : Palette (O t) b x y c d)
    (yt : y ∈ O t) (yz : y ≠ z) (paid : value v t {c,d} ≤ value v t (O t)) :
    value v t {h,z} ≤ value v t (insert x {a,y}) := by
  rcases mem_insert.mp R.xm with xb|xt
  · refine E.price.le.trans (mono_value E.trial.nn _ ?_)
    rw [E.pp,xb]
    exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
  by_cases xz : x = z
  · have high := E.yz_funded R xz paid
    rw [pair_price v t (E.toTwoLow.not_top E.zt),add_comm]
    have cost : value v t (insert x {a,y}) = v t x + value v t {a,y} := by
      simp only [value,sum_insert (show x ∉ ({a,y} : Finset G)
        by simp [(E.pad_a R.xm).symm,R.xy])]
    rw [cost,xz];exact add_le_add le_rfl high.le
  have tt := (E.two_heavy R.xturn yt yz xt xz).2
  have above := E.above
  rw [tt,erase_insert_of_ne yz,erase_insert_of_ne xz,erase_singleton,insert_empty_eq,
    pair_price v t R.xy.symm] at above
  rw [pair_price v t (E.toTwoLow.not_top E.zt),add_comm,
    triple_price v t (E.pad_a R.xm).symm R.xy (E.pad_a R.ym),add_left_comm,
    add_comm (v t x) (v t y)]
  exact add_le_add E.a_big.le above.le

theorem y_exit (R : Palette (O t) b x y c d)
    (D : Spoke v C O p t m {h,c} (Free u J (insert x {a,y})) J A σ)
    (W : Cargo u g b d J) (yt : y ∈ O t) (yz : y ≠ z)
    (screen : Screen v O t h b z c A) (ay : Whole v A {a,y})
    (paid : value v t {c,d} ≤ value v t (O t))
    (guard : Early.Guarded v A (insert x {a,y})) : False := by
  rcases W with eq|⟨db,eq⟩
  · subst J
    rw [E.triple_free R.dm] at D
    have cap := E.y_cover R yt yz paid
    exact D.finish E.toTwoLow guard ((atom_le E.trial.nn t (by simp)).trans cap)
      (Heads.raise (Cargo.bill (Or.inl rfl) E R.dm) cap)
  subst J;exact E.pair_exit R.xturn db D yt yz screen ay guard

theorem h_exit (R : Palette (O t) b x y c d)
    (D : Spoke v C O p t m {a,y} (Free u J (insert c {h,x})) J A σ)
    (W : Cargo u g b d J)
    (guard : Early.Guarded v A (insert c {h,x}))
    (high : value v t {h,z} ≤ value v t (insert c {h,x})) : False := by
  rcases W with eq|⟨db,eq⟩
  · subst J
    rw [E.triple_free R.dm] at D
    exact D.finish E.toTwoLow guard ((atom_le E.trial.nn t (by simp)).trans high)
      (Heads.raise (Cargo.bill (Or.inl rfl) E R.dm) high)
  subst J;exact E.high_switch R db
    (D.over E (by simp) (Free.sub ..) (insert_size (E.pad_h R.xm) c) guard)

end Compass

#print axioms Compass.y_exit
#print axioms Compass.h_exit

end
end EFXNPlusFive.CommonTopMenu
