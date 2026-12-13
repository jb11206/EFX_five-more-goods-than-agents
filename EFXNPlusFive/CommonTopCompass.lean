import EFXNPlusFive.CommonTopRound

/-! Fixed labelled data which persist through the anchor sweep.
The weak inequalities are enough for the upcoming menu tests. -/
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

structure Compass (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g z a b : G) : Prop
    extends FiveLow v C rank O p t m h u g where
  msrc : Source v O m
  pp : O p = {a,b}
  ab : a ≠ b
  zt : z ∈ O t
  want : Wants v O t {a,g}
  price : value v t {h,z} < value v t (O p)
  uz : v t u ≤ v t z
  gz : v t g ≤ v t z
  above : v t h < value v t ((O t).erase z)

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem compass (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) (pp : O p = {a,b}) (ab : a ≠ b)
    (want : Wants v O t {a,g}) : Compass v C rank O p t m h u g z a b := by
  have mixed := L.mixed_if_source msrc
  exact ⟨L.five msrc hz bid mk,msrc,pp,ab,hz,want,
    (le_max_left _ _).trans_lt (L.high_P msrc hz bid mk),L.u_price msrc hz bid mk,
    (L.spare_prices (L.first_cut mixed).2.2).1 z hz,L.any_t_price mixed hz bid⟩

end TwoLow

namespace Compass
variable (E : Compass v C rank O p t m h u g z a b)
include E

theorem ap : a ∈ O p := by rw [E.pp];simp
theorem bp : b ∈ O p := by rw [E.pp];simp
theorem ac : a ∈ C := (E.toTwoLow.paid.active p (by simp)).2 E.ap
theorem bc : b ∈ C := (E.toTwoLow.paid.active p (by simp)).2 E.bp
theorem tc (hx : x ∈ O t) : x ∈ C := (E.toTwoLow.paid.active t (by simp)).2 hx
theorem uc : u ∈ C := (E.toTwoLow.paid.active m (by simp)).2 E.toTwoLow.at_u
theorem pt_ne (hx : x ∈ O p) (hy : y ∈ O t) : x ≠ y :=
  fun e => (distinct E.toTwoLow.paid).1 (E.toTwoLow.paid.unique _ _ _ hx (e ▸ hy))

theorem ag : a ≠ g := fun eq => E.toTwoLow.spare.free p (eq ▸ E.ap)
theorem bg : b ≠ g := fun eq => E.toTwoLow.spare.free p (eq ▸ E.bp)
theorem ug : u ≠ g := fun eq => E.toTwoLow.spare.free m (eq ▸ E.toTwoLow.at_u)
theorem au : a ≠ u := fun eq => (distinct E.toTwoLow.paid).2.1
  (E.toTwoLow.paid.unique _ _ _ E.ap (eq ▸ E.toTwoLow.at_u))
theorem bu : b ≠ u := fun eq => (distinct E.toTwoLow.paid).2.1
  (E.toTwoLow.paid.unique _ _ _ E.bp (eq ▸ E.toTwoLow.at_u))
theorem ah : a ≠ h := fun eq => (distinct E.toTwoLow.paid).2.1
  (E.toTwoLow.paid.unique _ _ _ E.ap (eq ▸ E.toTwoLow.at_m))
theorem bh : b ≠ h := fun eq => (distinct E.toTwoLow.paid).2.1
  (E.toTwoLow.paid.unique _ _ _ E.bp (eq ▸ E.toTwoLow.at_m))
theorem tg (hx : x ∈ O t) : x ≠ g := fun eq => E.toTwoLow.spare.free t (eq ▸ hx)
theorem tu (hx : x ∈ O t) : x ≠ u := fun eq => E.toTwoLow.off_u (eq ▸ hx)

theorem a_big : v t z < v t a := by
  have price := E.price
  rw [E.pp,pair_price v t E.ab,pair_price v t (E.toTwoLow.not_top E.zt)] at price
  exact lt_of_not_ge (fun le => price.not_ge (by
    rw [add_comm (v t a)];exact add_le_add (E.highest.best t b E.bc) le))

theorem b_big : v t z < v t b := by
  have price := E.price
  rw [E.pp,pair_price v t E.ab,pair_price v t (E.toTwoLow.not_top E.zt)] at price
  exact lt_of_not_ge (fun le => price.not_ge (add_le_add (E.highest.best t a E.ac) le))

theorem h_a : Wants v O t {h,a} := by
  obtain ⟨i,path,buy⟩ := E.want
  rw [pair_comm] at buy
  exact ⟨i,path,buy.trans_le
    (major_pair E.trial.nn E.ah.symm (E.highest.best i g E.toTwoLow.spare.mem))⟩

theorem low_pair (rise : Rise v O A) (hx : x ∈ insert u (insert g (O t)))
    (hy : y ∈ insert u (insert g (O t))) : Whole v A {x,y} :=
  fun i => (E.oldPair i x hx y hy).trans (rise i)

theorem paid_u (rise : Rise v O A) (hx : x ∈ C) : Whole v A {x,u} :=
  fun i => (E.toTwoLow.plus_u E.msrc i x hx).trans (rise i)

theorem cheaper (hx : x ∈ C) (hy : h ≠ y) (paid : Whole v A {h,y}) :
    Whole v A {x,y} :=
  fun i => (major_pair E.trial.nn hy (E.highest.best i x hx)).trans (paid i)

theorem no_empty (D : Pose v O p t m P H A σ) (gy : g ∈ Q)
    (eq : A k = Q) : ∃ i, value v i (O i) < value v i (A i) := by
  exact ⟨k,(D.more k).resolve_left (fun e => E.toTwoLow.spare.free k (e ▸ eq.symm ▸ gy))⟩

end Compass

/-- The fixed b+g situation. Here x is the current h-pad and c the
other old T arm besides z. No b+x payment is assumed. -/
structure FixedPair (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (h u g z a b x c : G) (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m {b,g} {h,x} A σ
  physical : Parts C {b,g} {a,z,c,u} {h,x}
  tt : O t = {x,z,c}
  bg_home : HomeGuard v O t {b,g}
  hx_home : HomeGuard v O t {h,x}
  hz : Whole v A {h,z}
  ac : Whole v A {a,c}
  bc : Whole v A {b,c}

namespace FixedPair
variable (D : FixedPair v C O p t m h u g z a b x c A σ)
include D

omit [Fintype I] [Fintype G] in
theorem xt : x ∈ O t := by rw [D.tt];simp

omit [Fintype I] [Fintype G] in
theorem ct : c ∈ O t := by rw [D.tt];simp

omit [Fintype I] [Fintype G] in
theorem xz : x ≠ z := fun e => D.physical.th _ (show x ∈ ({a,z,c,u} : Finset G)
  by simp [e]) (by simp)

omit [Fintype I] [Fintype G] in
theorem xc : x ≠ c := fun e => D.physical.th _ (show x ∈ ({a,z,c,u} : Finset G)
  by simp [e]) (by simp)

theorem zc (E : Compass v C rank O p t m h u g z a b) : z ≠ c := by
  intro eq
  have size := E.triple
  rw [D.tt,eq,insert_eq_of_mem (mem_singleton_self c),card_pair D.xc] at size
  contradiction

theorem cover (E : Compass v C rank O p t m h u g z a b) :
    v t h ≤ v t z + v t c := by
  have hi := D.hx_home t (.refl : Home v O t t)
  rw [D.tt,triple_price v t D.xz D.xc (D.zc E),pair_comm,
    pair_price v t (E.toTwoLow.not_top D.xt).symm] at hi
  exact le_of_add_le_add_left hi

theorem round (E : Compass v C rank O p t m h u g z a b) :
    Round v C O p t m h u g a {b,g} {h,x} {a,z,c,u} A σ := by
  have az := E.pt_ne E.ap E.zt
  have ac := E.pt_ne E.ap D.ct
  have zc := D.zc E
  have zu := E.tu E.zt
  have cu := E.tu D.ct
  have ask : Wants v O t {g,a} := by rw [pair_comm];exact E.want
  refine ⟨D.state,D.physical,card_pair E.bg,card_pair (E.toTwoLow.not_top D.xt),
    ?_,by simp,by simp,by simp,by simp,ask,E.h_a,D.bg_home,D.hx_home,?_⟩
  · rw [card_insert_of_notMem (show a ∉ ({z,c,u} : Finset G) by simp [az,ac,E.au]),
      card_insert_of_notMem (show z ∉ ({c,u} : Finset G) by simp [zc,zu]),card_pair cu]
  refine Or.inr ⟨{z,c},?_,card_pair zc,by rw [pair_price v t zc];exact D.cover E⟩
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl <;> simp [zu,cu]

end FixedPair

#print axioms TwoLow.compass
#print axioms FixedPair.round

end
end EFXNPlusFive.CommonTopMenu
