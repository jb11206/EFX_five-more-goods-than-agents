import EFXNPlusFive.CommonSwapWinner

/-!
# A two-centre desk for any actual winning split [1545,1547]

The real mounted atom x is independent of the two remaining atoms y,w.
Swapping y,w changes no price, packet, source or physical assignment.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

structure SwapTable (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g a b x y w z : G)
    (B : I → Finset G) (ρ : Equiv.Perm I) : Prop
    extends TwoLow v C rank O p t m h u g, SwapWinner v C O p t m h a b g z x B ρ where
  hm : Home v O t m
  ab : O p = {a,b}
  yz : (O t).erase x = {y,w}
  zc : z ∉ C
  priv : ∀ i, i ≠ p → v i z ≤ value v i (O i)
  gate : ∃ k, Home v O t k ∧ value v k (O k) < value v k {a,u}

namespace SwapTable
variable (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
include s

theorem rev : SwapTable v C rank O p t m h u g a b x w y z B ρ :=
  ⟨s.toTwoLow,s.toSwapWinner,s.hm,s.ab,s.yz.trans (pair_comm _ _),s.zc,s.priv,s.gate⟩

theorem ap : a ∈ O p := by rw [s.ab];simp
theorem bp : b ∈ O p := by rw [s.ab];simp
theorem ye : y ∈ (O t).erase x := by rw [s.yz];simp
theorem we : w ∈ (O t).erase x := by rw [s.yz];simp
theorem yt : y ∈ O t := mem_of_mem_erase s.ye
theorem wt : w ∈ O t := mem_of_mem_erase s.we
theorem yw : y ≠ w := by
  intro e'
  have n : ((O t).erase x).card = 2 := by rw [card_erase_of_mem s.label,s.triple]
  rw [s.yz,e',insert_eq_of_mem (mem_singleton_self _),card_singleton] at n; contradiction

theorem ac : a ∈ C := (s.paid.active p (by simp)).2 s.ap
theorem uc : u ∈ C := (s.paid.active m (by simp)).2 s.toTwoLow.at_u
theorem yc : y ∈ C := (s.paid.active t (by simp)).2 s.yt
theorem wc : w ∈ C := (s.paid.active t (by simp)).2 s.wt
theorem ha : h ≠ a := fun e' => (distinct s.paid).2.1
  (s.paid.unique _ _ _ s.ap (e' ▸ s.toTwoLow.at_m))
theorem hy : h ≠ y := fun e' => (distinct s.paid).2.2
  (s.paid.unique _ _ _ s.yt (e' ▸ s.toTwoLow.at_m))
theorem ua : u ≠ a := fun e' => (distinct s.paid).2.1
  (s.paid.unique _ _ _ s.ap (e' ▸ s.toTwoLow.at_u))
theorem uy : u ≠ y := fun e' => (distinct s.paid).2.2
  (s.paid.unique _ _ _ s.yt (e' ▸ s.toTwoLow.at_u))
theorem ay : a ≠ y := fun e' => (distinct s.paid).1
  (s.paid.unique _ _ _ s.ap (e'.symm ▸ s.yt))
theorem zn (cc : c ∈ C) : z ≠ c := fun e' => s.zc (e'.symm ▸ cc)

theorem six : Six h u z a y w := by
  constructor
  · simp [s.toTwoLow.hu,(s.zn s.highest.label).symm,s.ha,s.hy,s.rev.hy]
  · simp [(s.zn s.uc).symm,s.ua,s.uy,s.rev.uy]
  · simp [s.zn s.ac,s.zn s.yc,s.zn s.wc]
  · simp [s.ay,s.rev.ay]
  exact s.yw

theorem size : 2 ≤ ({b,g,x} : Finset G).card := by
  rw [s.toTwoLow.swapped_size s.bp s.label]; decide

theorem stage : Stage {b,g,x} {h,u,z,a,y,w} p m t B := by
  have eq : insert z (insert a ((O t).erase x) ∪ O m) = ({h,u,z,a,y,w} : Finset G) := by
    ext q; rw [s.yz,s.topPair]; simp only [mem_insert,mem_union,mem_singleton]; tauto
  rw [←eq]
  exact s.toTwoLow.desk_stage s.hm s.pose s.parts s.size s.held

theorem cone : Cone v O B (desk v O B p) p m t h u :=
  s.toTwoLow.desk_cone s.hm s.pose s.size

theorem bigger (i : I) (hi : Other p m i) : value v i (O i) ≤ desk v O B p i := by
  simpa only [desk,ite_eq_right hi.1] using s.pose.rise i

theorem bills (i : I) (hi : Other p m i) :
    Pays v (fun r => v r h) {b,g,x} i (desk v O B p i) :=
  ⟨((s.toTwoLow.inside_setup s.hm).cap i).trans (s.bigger i hi),
    by simp only [desk,ite_eq_right hi.1];exact s.charged i⟩

theorem ph : v p h ≤ v p z := by
  simpa only [s.held,value,sum_singleton] using
    ((s.toTwoLow.inside_setup s.hm).cap p).trans (s.pose.rise p)

theorem cheap : Heads v p {b,g,x} (v p h) :=
  heads_of_ge s.trial.nn (s.low p (.inr rfl)).1.le

theorem cheapM : Heads v m {b,g,x} (v m h) :=
  heads_of_ge s.trial.nn (s.low m (.inl s.hm)).1.le

theorem mount : ∃ k σ, Arrival v (fun i => v i h) (desk v O B p)
    {b,g,x} (insert y (insert z {h,w})) {a,u} p m k (switched B σ t {a,u}) ∧
    ∀ i, InX v O p t i → σ i = i := by
  obtain ⟨k,tk,bid⟩ := s.gate
  have rise : desk v O B p k < value v k {a,u} := by rw [s.cone.oldPrice k tk];exact bid
  have aim := rise.trans_le (major_pair s.trial.nn s.toTwoLow.hu (s.highest.best k _ s.ac))
  obtain ⟨σ,route,fixed⟩ := s.cone.mixed_path s.stage tk aim
  exact ⟨k,σ,(two_mounts s.stage route s.six s.bills
    (fun i => s.highest.best i u s.uc) (fun i => s.highest.best i a s.ac) rise.le).2,fixed⟩

#print axioms mount

end SwapTable
end EFXNPlusFive.CommonTopMenu
