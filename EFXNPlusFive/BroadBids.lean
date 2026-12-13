import EFXNPlusFive.BroadBlock

/-! Exhaustive three-article comparisons used by the two-slot market.
The omitted stock is balanced one physical label at a time. -/
namespace EFXNPlusFive.Homogeneous.Broad
open Finset Quartet Exchange Single
open ProtectedStop (PairSource Sole CycleFrame Cycle PhysicalOffer Offered BroadFrame
  source_only three_charged_rows high_cone named_pair walk_away)

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}
  {D L : Finset I} {F H : I → ℝ} {U V A : I → Finset G} {S Z : Finset G}
  {σ : Equiv.Perm I} {α β : ℝ}



namespace Twin
variable (s : Twin v C h ρ B c d p i k j)
include s

theorem front (deny : Blocked v (rows ρ i) B k j R S T) :
    Blocked v (rows ρ i) B k j S R T := by
  intro r rd rk rj sale
  apply deny r rd rk rj
  apply sale.permute (Within.swap s.kd s.jd)
  intro a _
  by_cases ak : a = k
  · subst a; simp [extra,pairBook,rk.symm,rj.symm,s.kj]
  by_cases aj : a = j
  · subst a; simp [extra,pairBook,rk.symm,rj.symm,s.kj]
  rw [Equiv.swap_apply_of_ne_of_ne ak aj]
  by_cases ar : a = r
  · simp [extra,ar]
  simp [extra,pairBook,ar,ak,aj]

theorem back (deny : Blocked v (rows ρ i) B k j R S T) :
    Blocked v (rows ρ i) B k j R T S := by
  intro r rd rk rj sale
  apply deny r rd rk rj
  apply sale.permute (Within.swap s.jd rd)
  intro a _
  by_cases aj : a = j
  · subst a; simp [extra,rj.symm]
  by_cases ar : a = r
  · subst a; simp [extra,rj.symm]
  rw [Equiv.swap_apply_of_ne_of_ne aj ar]
  simp [extra,pairBook,ar,aj]

theorem turn (deny : Blocked v (rows ρ i) B k j R S T) :
    Blocked v (rows ρ i) B k j S T R := s.back (s.front deny)

end Twin


namespace Sheet
variable (s : Sheet v C h ρ B c d p i k j u b x y f z)
include s


theorem coverP : Covered v ρ B h i {u,d} := s.pair_covered s.uC s.deck.pd s.ud
theorem coverK : Covered v ρ B h i {f,c} := s.pair_covered s.fC s.deck.pc s.fc
theorem coverJ : Covered v ρ B h i {u,z} := s.pair_covered s.uC s.zC s.uz

theorem i_buys_K (pay : v i u ≤ α) : Face v i α {f,c} :=
  Face.two s.fc (s.i_next.trans pay) (s.i_pad.trans pay)

theorem j_buys_P (pay : v j f ≤ α) : Face v j α {u,d} :=
  Face.two s.ud (s.j_prev.trans pay) (s.flip.j_pad.trans pay)

theorem blockRKP (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c})
    (nr : Novel B ρ i R) (cr : Certified v ρ B h i k j R)
    (lC : l ∈ C) (lh : l ≠ h)
    (bal : ∀ g, mark R g + mark {f,c} g + mark {u,d} g + bit l g =
      mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g) :
    Blocked v (rows ρ i) B k j R {f,c} {u,d} := by
  refine s.block lC lh cr.covered s.coverK s.coverP bal ?_
  intro r q ld
  exact ld.opposite nr cr (fk.via s.clear s.onlyK) s.onlyK (up.via s.clear s.onlyP)
    (fun _ pt => s.i_buys_K ((in_packet s.nn i (by simp)).trans pt))
    (fun _ ps => s.j_buys_P ((in_packet s.nn j (by simp)).trans ps))

theorem blockTKP (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Blocked v (rows ρ i) B k j {x,y,b} {f,c} {u,d} := by
  apply s.blockRKP up fk s.novelT s.billT s.zC s.zh
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,
    mark_two s.fc,mark_three s.xy s.bx.symm s.by'.symm]
  omega

theorem blockUKP (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Blocked v (rows ρ i) B k j {x,y,z} {f,c} {u,d} := by
  apply s.blockRKP up fk s.novelU s.billU s.bC s.bh
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,
    mark_two s.fc,mark_three s.xy s.xz s.yz]
  omega

theorem blockSKP (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Blocked v (rows ρ i) B k j {x,b,z} {f,c} {u,d} := by
  apply s.blockRKP up fk s.novelS (s.billS up fk) s.yC s.yh
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,
    mark_two s.fc,mark_three s.bx.symm s.xz s.bz]
  omega

theorem blockTKK :
    Blocked v (rows ρ i) B k j {x,y,b} {f,c} {z,d} := by
  refine s.block s.uC s.uh s.billT.covered s.coverK s.other.flip.coverK ?_ ?_
  · intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.zd,
      mark_two s.fc,mark_three s.xy s.bx.symm s.by'.symm]
    omega
  intro r q ld
  exact ld.doubleK s.novelT s.novelK s.other.flip.novelK s.onlyK s.other.flip.onlyK
    (fun _ pf pz => s.j_buys_T ((in_packet s.nn j (by simp)).trans pf)
      ((in_packet s.nn j (by simp)).trans pz))

theorem blockTKJ (via : Via v ρ B j {x,y,b}) :
    Blocked v (rows ρ i) B k j {x,y,b} {f,c} {u,z} := by
  refine s.block s.deck.pd s.deck.flip.ch s.billT.covered s.coverK s.coverJ ?_ ?_
  · intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.uz,
      mark_two s.fc,mark_three s.xy s.bx.symm s.by'.symm]
    omega
  intro r q ld
  exact ld.doubleK s.novelT s.novelK s.novelJ s.onlyK (s.onlyJ via)
    (fun _ pf pz => s.j_buys_T ((in_packet s.nn j (by simp)).trans pf)
      ((in_packet s.nn j (by simp)).trans pz))

theorem b_offered (bid : Bid v ρ B {b,c}) : Offered v ρ B c d i b := by
  obtain ⟨t,tn,req⟩ := bid
  exact ⟨t,tn,Or.inl ⟨s.bi,req⟩⟩

theorem i_double (up : Bid v ρ B {u,d}) (bp : Bid v ρ B {b,c})
    (pu : v i u ≤ α) (pb : v i b ≤ α) : Face v i α {x,y,z} := by
  obtain ⟨t,tn,req|req⟩ := s.ov
  · exact s.i_buys_U up ⟨t,tn,req.2⟩ pu
  · exact (s.pivot (s.b_offered bp)).flip.i_buys_U bp ⟨t,tn,req.2⟩ pb

theorem blockUPP :
    Blocked v (rows ρ i) B k j {x,y,z} {u,d} {b,c} := by
  refine s.block s.fC s.fh s.billU.covered s.coverP (s.pair_covered s.bC s.deck.pc s.bc) ?_ ?_
  · intro g
    rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,
      mark_two s.bc,mark_three s.xy s.xz s.yz]
    omega
  intro r q ld
  have up := ld.swap.bid s.novelP
  have bp := ld.tail.swap.bid (s.novel_free (by simp))
  have sb := (s.pivot (s.b_offered bp)).flip
  exact ld.doubleP s.novelU s.novelP sb.novelP s.onlyU s.onlyP sb.onlyP
    (fun _ pu pb => s.i_double up bp ((in_packet s.nn i (by simp)).trans pu)
      ((in_packet s.nn i (by simp)).trans pb))


end Sheet
end EFXNPlusFive.Homogeneous.Broad
