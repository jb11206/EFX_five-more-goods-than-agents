import EFXNPlusFive.OneLowResidual

/-! Completion of [1696] from the genuine alternating stop and the
one-low-paired-holder condition. The alternating live-triangle case
is a different obligation, not hidden in this theorem. -/
namespace EFXNPlusFive.Homogeneous.OneLow
open Finset Quartet ProtectedStop CommonTopRepair

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ a b t : I} {B : I → Finset G}
  {h c d x y : G} {p : I → ℕ}

/-- The active bank has exactly one third paired slot other than a,b. -/
theorem third_slot (s : Deck v C h ρ B c d) (hc : C.card = 9)
    (ha : PairSource v ρ B a) (hb : PairSource v ρ B b) :
    ∃ j, j ≠ ρ ∧ j ≠ a ∧ j ≠ b ∧ (B j).card = 2 := by
  classical
  let P := chargedRows C B
  have hP : P.card = 4 := (s.reserve hc).four
  have hnot : ¬P ⊆ ({ρ,a,b} : Finset I) := by
    intro he
    have hle := card_le_card he
    have h3 : ({ρ,a,b} : Finset I).card ≤ 3 :=
      (card_insert_le _ _).trans (by
        have h2 := card_insert_le a ({b} : Finset I)
        rw [card_singleton] at h2
        omega)
    omega
  obtain ⟨j,hj,hn⟩ := not_subset.mp hnot
  have jn : j ≠ ρ := fun he => hn (he.symm ▸ mem_insert_self _ _)
  have ja : j ≠ a := fun he => hn (he.symm ▸ (by simp))
  have jb : j ≠ b := fun he => hn (he.symm ▸ (by simp))
  exact ⟨j,jn,ja,jb,(s.reserve hc).pairs j hj jn⟩

/-- The full one-low stop exclusion, with original valuations and actual
nine-good stock. Genericity is used only for the strict old holder
comparison. -/
theorem one_low_stop_exit (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (hc : C.card = 9)
    (nn : ∀ i g, 0 ≤ v i g)
    (gen : Function.Injective (value v b))
    (z : Stop v ρ B h c d x y a b t)
    (other : ∀ j, j ≠ ρ → j ≠ b → (B j).card = 2 → Top v C j h) :
    ∃ alloc : OwnerMap I G, IsEFX v alloc := by
  classical
  by_contra no
  have highOther (j : I) (hj : PairSource v ρ B j) (jb : j ≠ b) : Top v C j h :=
    other j hj.1 jb hj.2.2
  have highA := highOther a z.first z.separate
  have xy : x ≠ y := by
    intro he
    have hcard := z.last.2.2
    rw [z.packet,he,insert_eq_of_mem (mem_singleton_self _),card_singleton] at hcard
    omega
  obtain ⟨xc,yc,_,_,xnc,_,_,yd⟩ := s.pair_info z.last.1 z.packet xy
  have hnot : ¬ Top v C b h := fun hh => (not_lt_of_ge (hh.2 x xc)) z.badHolder
  have ord := pr.high a b highA hnot
  obtain ⟨u,w,uw,aB⟩ := card_eq_two.mp z.first.2.2
  obtain ⟨uc,wc,_,_,_,_,ud,wd⟩ := s.pair_info z.first.1 aB uw
  have hy : y ∈ B b := by simp [z.packet]
  have uy := s.no_cross z.separate (show u ∈ B a by simp [aB]) hy
  have wy := s.no_cross z.separate (show w ∈ B a by simp [aB]) hy
  have noBt := o.no_self s z.last.1 z.buyer z.packet xy z.request.2
  have cheap : ∀ Q ⊆ ({u,w,y,d} : Finset G), Q.card = 2 → ∃ g ∈ C, value v b Q < v b g := by
    refine residual_four_cheap s o z.first.1 z.last.1 z.separate z.buyer ord z.path noBt
      (packet_pair xc s.pc xnc) (insert_subset uc (insert_subset wc (insert_subset yc
        (singleton_subset_iff.mpr s.pd)))) (by simp [uw,uy,ud,wy,wd,yd]) z.request.2 ?_
    intro g
    have hnm : u ∉ ({w,y,d} : Finset G) := by simp [uw,uy,ud]
    rw [aB,z.packet,mark_two xnc,mark_two uw,mark_two xy,mark_insert hnm,mark_three wy wd yd]
    omega
  obtain ⟨j,jn,ja,jb,jpair⟩ := third_slot s hc z.first z.last
  obtain ⟨k,l,kl,jB⟩ := card_eq_two.mp jpair
  obtain ⟨f,hf,hmax⟩ := exists_max_image C (v b) ⟨x,xc⟩
  have hfx := low_maximum z s o nn no gen hc jn ja.symm jb.symm highA
    (other j jn jb jpair) aB jB uw kl cheap ⟨hf,hmax⟩
  have bTop : Top v C b x := hfx ▸ (show Top v C b f from ⟨hf,hmax⟩)
  have headsL (i : I) (ni : i ≠ ρ) : Heads v i {u,w,y} (value v i (B i)) := by
    have hP : value v i {u,w} ≤ value v i (B i) := by
      simpa [aB] using source_pays z.first.2.1 z.first.1 i ni
    have hU : value v i {u,y} ≤ value v i (B i) := le_of_not_gt (fun hn =>
      no (residual_arm_return z s o nn no pr hc aB uw ni bTop hn highOther))
    have hW : value v i {w,y} ≤ value v i (B i) := le_of_not_gt (fun hn =>
      no (residual_arm_return z s o nn no pr hc (by rw [aB,pair_comm]) uw.symm ni bTop hn highOther))
    intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simpa [uw,uy] using hW
    · simpa [erase_insert_of_ne uw,wy] using hU
    · simpa [erase_insert_of_ne uy,erase_insert_of_ne wy] using hP
  apply no
  by_cases quiet : Heads v ρ {u,w,y} (v ρ h)
  · exact quiet_exact s nn (o.clear s) z.first.1 z.last.1 z.separate z.buyer z.path
      noBt aB z.packet uw xy xc bTop z.request.2.le quiet headsL
  · unfold Heads at quiet
    push Not at quiet
    have high : ∃ e ∈ ({u,w,y} : Finset G), v ρ h ≤ value v ρ (({u,w,y} : Finset G).erase e) :=
      let ⟨e,he,hv⟩ := quiet
      ⟨e,he,hv.le⟩
    have direct {r : I} (rn : r ≠ ρ) (br : Walk (Edge v ρ B) b r)
        (gain : value v r (B r) ≤ value v r {h,d}) : ∃ alloc : OwnerMap I G, IsEFX v alloc :=
      direct_high_exact s nn (o.clear s) z.first.1 z.last.1 z.separate z.buyer rn
        z.path br noBt aB z.packet uw xy xc z.request.2.le gain high headsL
    rcases good_last z s o highOther with ⟨r,rn,br,hr⟩ | ⟨m,g,r,ms,rn,br,req,hgood⟩
    · exact direct rn br hr.le
    obtain ⟨l',gl,mB⟩ := named_pair ms req.1
    obtain ⟨gc,lc,_,lh,_,_,gd,_⟩ := s.pair_info ms.1 mB gl
    rcases hgood with buyer | holder
    · apply direct rn br
      have hm := req.2
      rw [v_two v r gd] at hm
      rw [v_two v r s.flip.ch.symm]
      exact hm.le.trans (add_le_add buyer le_rfl)
    have ma : m ≠ a := fun he => z.noPaired b r g z.last br (he ▸ req)
    have mb : m ≠ b := fun he =>
      (o.no_self s.flip ms.1 rn mB gl req.2) (he.symm ▸ br)
    have gainM : value v m (B m) ≤ value v m {h,l'} := by
      rw [mB,v_two v m gl,v_two v m lh.symm]
      exact add_le_add holder le_rfl
    refine high_three_returns s nn (o.clear s) z.first.1 z.last.1 ms.1 z.buyer rn ms.1
      z.path br (show Walk (Edge v ρ B) m m from .refl)
      (Or.inl noBt)
      (Or.inr (fun pa => ma (source_only ms.2.1 pa).symm))
      (Or.inr (fun pb => mb (source_only ms.2.1 pb).symm))
      high z.request.2.le req.2.le gainM ?_ headsL
      ?_ ?_ ?_
    · intro q
      rw [aB,z.packet,mB,mark_three uw uy wy,mark_two xnc,mark_two gd,mark_two lh.symm,
        mark_two uw,mark_two xy,mark_two gl]
      omega
    · exact ⟨(card_pair xnc).le,insert_subset xc (singleton_subset_iff.mpr s.pc)⟩
    · exact ⟨(card_pair gd).le,insert_subset gc (singleton_subset_iff.mpr s.pd)⟩
    · exact ⟨(card_pair lh.symm).le,insert_subset s.peak.1 (singleton_subset_iff.mpr lc)⟩

#print axioms one_low_stop_exit
end EFXNPlusFive.Homogeneous.OneLow
