import EFXNPlusFive.CommonTopFixedShift

/-! The four variable pads of the crossing sweep are always
exactly b and the three labels of T. The two anchors are h and a;
only the a-anchor is restricted to a non-z label of T. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {Q J : Finset G} {q y w c d l : G} {s : I}

structure Palette (T : Finset G) (b x y c d : G) : Prop where
  all : insert b T = {x,y,c,d}
  xy : x ≠ y
  xc : x ≠ c
  xd : x ≠ d
  yc : y ≠ c
  yd : y ≠ d
  cd : c ≠ d

namespace Palette
variable (R : Palette T b x y c d)
include R

omit [Fintype I] [Fintype G] in
theorem swap : Palette T b x y d c :=
  ⟨by rw [R.all,pair_comm c d],R.xy,R.xd,R.xc,R.yd,R.yc,R.cd.symm⟩

omit [Fintype I] [Fintype G] in
theorem xturn : Palette T b c y x d :=
  ⟨by rw [R.all]; ext l;simp only [mem_insert,mem_singleton];tauto,
    R.yc.symm,R.xc.symm,R.cd,R.xy.symm,R.yd,R.xd⟩

omit [Fintype I] [Fintype G] in
theorem yturn : Palette T b x c y d :=
  ⟨by rw [R.all]; ext l;simp only [mem_insert,mem_singleton];tauto,
    R.xc,R.xy,R.xd,R.yc.symm,R.cd,R.yd⟩

omit [Fintype I] [Fintype G] in
theorem cases (hl : l ∈ insert b T) : l = x ∨ l = y ∨ l = c ∨ l = d := by
  rw [R.all] at hl
  simpa only [mem_insert,mem_singleton] using hl

omit [Fintype I] [Fintype G] in
theorem xm : x ∈ insert b T := by rw [R.all];simp
omit [Fintype I] [Fintype G] in
theorem ym : y ∈ insert b T := by rw [R.all];simp
omit [Fintype I] [Fintype G] in
theorem cm : c ∈ insert b T := by rw [R.all];simp
omit [Fintype I] [Fintype G] in
theorem dm : d ∈ insert b T := by rw [R.all];simp

omit [Fintype I] [Fintype G] in
theorem unpad (nb : b ∉ T) (db : d = b) : T = {x,y,c} := by
  have xb := R.xd.trans_eq db
  have yb := R.yd.trans_eq db
  have cb := R.cd.trans_eq db
  have e := congrArg (fun K : Finset G => K.erase b) R.all
  simpa only [erase_insert nb,db,erase_insert_of_ne xb,erase_insert_of_ne yb,
    erase_insert_of_ne cb,erase_singleton,insert_empty_eq] using e

end Palette

namespace Compass
variable (E : Compass v C rank O p t m h u g z a b)
include E

theorem off_b : b ∉ O t := fun hb => E.pt_ne E.bp hb rfl

theorem pad_core (hx : x ∈ insert b (O t)) : x ∈ C :=
  (mem_insert.mp hx).elim (fun eq => eq ▸ E.bc) (fun h' => E.tc h')

theorem pad_h (hx : x ∈ insert b (O t)) : h ≠ x :=
  (mem_insert.mp hx).elim (fun eq => eq ▸ E.bh.symm) (fun h' => E.toTwoLow.not_top h')

theorem pad_a (hx : x ∈ insert b (O t)) : a ≠ x :=
  (mem_insert.mp hx).elim (fun eq => eq ▸ E.ab) (fun h' => E.pt_ne E.ap h')

theorem pad_g (hx : x ∈ insert b (O t)) : x ≠ g :=
  (mem_insert.mp hx).elim (fun eq => eq ▸ E.bg) (fun h' => E.tg h')

theorem pad_u (hx : x ∈ insert b (O t)) : x ≠ u :=
  (mem_insert.mp hx).elim (fun eq => eq ▸ E.bu) (fun h' => E.tu h')

theorem colours : C = insert h (insert a (insert u (insert g (insert b (O t))))) := by
  ext l
  rw [E.toTwoLow.pad_parts.cover,E.pp]
  simp only [mem_insert,mem_singleton]
  tauto

theorem four_free (R : Palette (O t) b x y c d) :
    ({c,d,g,u} : Finset G).card = 4 := by
  rw [card_insert_of_notMem (show c ∉ ({d,g,u} : Finset G)
      by simp [R.cd,E.pad_g R.cm,E.pad_u R.cm]),
    card_insert_of_notMem (show d ∉ ({g,u} : Finset G)
      by simp [E.pad_g R.dm,E.pad_u R.dm]),card_pair E.ug.symm]

theorem palette_parts (R : Palette (O t) b x y c d) :
    Parts C {a,y} {c,d,g,u} {h,x} := by
  refine ⟨?_,?_,?_,?_⟩
  · intro l;rw [E.colours,R.all];simp only [mem_insert,mem_singleton];tauto
  · intro l hl
    rcases mem_insert.mp hl with eq|eq
    · rw [eq];simp [E.pad_a R.cm,E.pad_a R.dm,E.ag,E.au]
    rw [mem_singleton.mp eq];simp [R.yc,R.yd,E.pad_g R.ym,E.pad_u R.ym]
  · intro l hl
    rcases mem_insert.mp hl with eq|eq
    · rw [eq];simp [E.ah,E.pad_a R.xm]
    rw [mem_singleton.mp eq];simp [(E.pad_h R.ym).symm,R.xy.symm]
  intro l hl hh
  rcases mem_insert.mp hh with eq|eq
  · rw [eq] at hl; simp [E.pad_h R.cm,E.pad_h R.dm,E.toTwoLow.hg,E.toTwoLow.hu] at hl
  rw [mem_singleton.mp eq] at hl
  simp [R.xc,R.xd,E.pad_g R.xm,E.pad_u R.xm] at hl

theorem budget (R : Palette (O t) b x y c d) :
    v t b + value v t (O t) = v t x + (v t y + (v t c + v t d)) := by
  have total := congrArg (value v t) R.all
  simpa only [value,sum_insert E.off_b,
    sum_insert (show x ∉ ({y,c,d} : Finset G) by simp [R.xy,R.xc,R.xd]),
    sum_insert (show y ∉ ({c,d} : Finset G) by simp [R.yc,R.yd]),
    sum_insert (show c ∉ ({d} : Finset G) by simp [R.cd]),sum_singleton] using total

theorem budget_equation (R : Palette (O t) b x y c d) :
    value v t (O p) + value v t (O t) =
      v t x + (value v t {a,y} + value v t {c,d}) := by
  rw [E.pp,pair_price v t E.ab,pair_price v t (E.pad_a R.ym),pair_price v t R.cd,
    add_assoc,E.budget R,add_left_comm (v t a) (v t x),add_assoc (v t a)]

theorem funded (R : Palette (O t) b x y c d) (home : HomeGuard v O t {h,x}) :
    v t h + v t h ≤ value v t {a,y} + value v t {c,d} := by
  have cost := home t (.refl : Home v O t t)
  rw [pair_price v t (E.pad_h R.xm)] at cost
  have both := add_le_add E.high cost
  rw [E.budget_equation R,← add_assoc,add_comm _ (v t x)] at both
  exact le_of_add_le_add_left both

theorem yz_funded (R : Palette (O t) b x y c d) (xz : x = z)
    (guard : value v t {c,d} ≤ value v t (O t)) :
    v t h < value v t {a,y} := by
  have high := E.price
  rw [← xz,pair_price v t (E.pad_h R.xm),add_comm] at high
  have both := add_lt_add_left high (value v t (O t))
  rw [E.budget_equation R,add_assoc] at both
  have key := lt_of_add_lt_add_left both
  exact lt_of_not_ge (fun le => key.not_ge (add_le_add le guard))

end Compass

#print axioms Compass.palette_parts
#print axioms Compass.funded
#print axioms Compass.yz_funded

end
end EFXNPlusFive.CommonTopMenu
