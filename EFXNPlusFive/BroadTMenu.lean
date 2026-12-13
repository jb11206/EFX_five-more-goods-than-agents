import EFXNPlusFive.BroadDesk

/-! Eliminate the three menus whose debt contains both middle arms
and the unused arm b. -/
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


theorem pair_AC (a b c : G) : ({a,c} : Finset G) ⊆ {a,b,c} :=
  insert_subset (by simp) (singleton_subset_iff.mpr (by simp))

theorem pair_BC (a b c : G) : ({b,c} : Finset G) ⊆ {a,b,c} :=
  insert_subset (by simp) (singleton_subset_iff.mpr (by simp))

theorem pair_AB (a b c : G) : ({a,b} : Finset G) ⊆ {a,b,c} :=
  insert_subset (by simp) (singleton_subset_iff.mpr (by simp))


namespace Sheet
variable (s : Sheet v C h ρ B c d p i k j u b x y f z)
include s


theorem j_any : Bid v ρ B {f,c} ∨ Bid v ρ B {z,c} := by
  obtain ⟨l,w,req⟩ := s.rotate.offer
  have mem := req.req.1
  rw [s.Xj,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact Or.inl ⟨_,req.tn,req.req.2⟩
  · exact Or.inr ⟨_,req.tn,req.req.2⟩

theorem f_any : Bid v ρ B {f,c} ∨ Bid v ρ B {f,d} := by
  obtain ⟨t,tn,req|req⟩ := s.ov
  · exact Or.inl ⟨t,tn,req.2⟩
  · exact Or.inr ⟨t,tn,req.2⟩

variable (mkt : Board v ρ B i k j U)
include mkt

theorem banTP (view : Shown (rows ρ i) (pairBook B k j {x,y,b} {u,d}) U) : False := by
  obtain ⟨_,up,ks,_⟩ := s.two_info (view.sold mkt.paid) s.novelT s.novelP
  have dsk := s.desk mkt view s.billT.covered s.coverP s.fz s.fc s.zc
    s.fC s.zC s.deck.pc s.fh s.zh s.deck.ch (standard mkt s.safeJ)
    (s.testTPK mkt view up) (s.other.testTPK mkt view up) (by
      intro g
      rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,
        mark_three s.xy s.bx.symm s.by'.symm,mark_three s.fz s.fc s.zc]
      omega)
  apply dsk.choose
  · intro cs ct
    apply dsk.take cs ct
    rcases s.j_any with kf|kz
    · exact s.upgrade (s.purchase up kf) (pair_AC _ _ _)
    · exact s.upgrade (s.other.purchase up kz) (pair_BC _ _ _)
  · intro cr ct
    apply dsk.swap.take cr ct
    apply flip_pair s.kd s.jd s.kj
    apply s.one_play (ks.resolve_right (s.onlyP.ban s.srcK s.kj)) (fun _ _ _ => le_rfl)
    unfold old
    rw [s.Xj]
    exact v_mono v s.nn _ (pair_AB _ _ _)

theorem banTK (view : Shown (rows ρ i) (pairBook B k j {x,y,b} {f,c}) U)
    (alt : Bid v ρ B {u,d} ∨ Bid v ρ B {z,d}) : False := by
  have fk := (s.two_info (view.sold mkt.paid) s.novelT s.novelK).2.1
  have dsk := s.desk mkt view s.billT.covered s.coverK s.uz s.ud s.zd
    s.uC s.zC s.deck.pd s.uh s.zh s.deck.flip.ch (s.testTKJ mkt view alt)
    (s.testTKP mkt view fk) (s.testTKK mkt view fk) (by
      intro g
      rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.fc,
        mark_three s.xy s.bx.symm s.by'.symm,mark_three s.uz s.ud s.zd]
      omega)
  apply dsk.choose_two (fun _ _ qt => s.i_buys_K ((in_packet s.nn _ (by simp)).trans qt))
  intro cs ct
  rcases alt with up|zk
  · exact dsk.take cs ct (s.upgrade (flip_pair s.kd s.jd s.kj (s.purchase up fk)) (pair_AC _ _ _))
  · refine dsk.take_pick cs ct
      (s.promote (zk.via s.clear s.other.flip.onlyK) (pair_BC _ _ _))
      (fk.via s.clear s.onlyK) ?_
    exact fun _ pf pz => s.j_buys_T ((in_packet s.nn j (by simp)).trans pf)
      ((in_packet s.nn j (by simp)).trans pz)

theorem banTJ (view : Shown (rows ρ i) (pairBook B k j {x,y,b} {u,z}) U)
    (via : Via v ρ B j {x,y,b}) : False := by
  have bid := (s.two_info (view.sold mkt.paid) s.novelT s.novelJ).2.1
  have dsk := s.desk mkt view s.billT.covered s.coverJ s.fc s.fd s.deck.cd
    s.fC s.deck.pc s.deck.pd s.fh s.deck.ch s.deck.flip.ch
    (s.testTJK mkt view (s.J_needs_P bid) via)
    (s.flip.testTJK mkt view (s.flip.J_needs_P bid) via)
    (standard mkt s.safePads) (by
      intro g
      rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.uz,
        mark_three s.xy s.bx.symm s.by'.symm,mark_three s.fc s.fd s.deck.cd]
      omega)
  apply dsk.choose
  · intro cs ct
    refine dsk.take_pick cs ct ?_ (bid.via s.clear (s.onlyJ via)) ?_
    · rcases s.f_any with fc|fd
      · exact s.promote (fc.via s.clear s.onlyK) (pair_AB _ _ _)
      · exact s.promote (fd.via s.clear s.flip.onlyK) (pair_AC _ _ _)
    exact fun _ pz pf => s.j_buys_T ((in_packet s.nn j (by simp)).trans pf)
      ((in_packet s.nn j (by simp)).trans pz)
  · intro cr ct
    apply dsk.swap.take cr ct
    rcases s.f_any with fc|fd
    · exact s.upgrade (s.pair_play (fc.via s.clear s.onlyK) via
        (Or.inl (s.onlyK.ban s.srcJ s.kj.symm))) (pair_AB _ _ _)
    · exact s.upgrade (s.pair_play (fd.via s.clear s.flip.onlyK) via
        (Or.inl (s.flip.onlyK.ban s.srcJ s.kj.symm))) (pair_AC _ _ _)


end Sheet
end EFXNPlusFive.Homogeneous.Broad
