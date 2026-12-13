import EFXNPlusFive.CommonSwapPost

/-!
# Every request for a high pair has the same actual source [1545 §1]

The central offer test applies to the genuine mixed-pair holder. A
bare source is ruled out directly. The surviving slot is identified
with the actual winning holder by uniqueness of the physical label b.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

namespace SwapPost
variable (s : SwapPost v C rank O p t m h u g a b x y w z B ρ V)
include s

theorem flip : SwapPost v C rank O p t m h u g a b x w y z B ρ V := by
  have stock : insert y (insert z ({h,w} : Finset G)) = insert w (insert z {h,y}) := by
    ext c; simp only [mem_insert,mem_singleton];tauto
  exact ⟨s.toSwapTable.rev,by rw [stock];exact s.rack,s.fixed,s.retain,s.slots,s.shut,s.clear,s.small⟩

theorem floor (i : I) (oi : Other p m i) : value v i (O i) ≤ value v i (V i) :=
  (s.pose.rise i).trans (s.retain i oi)

theorem zpaid (i : I) (oi : Other p m i) : v i z ≤ value v i (V i) :=
  (s.priv i oi.1).trans (s.floor i oi)

theorem holder : InX v O p t (ρ.symm p) := by
  have pin := ρ.apply_symm_apply p
  constructor
  · intro he
    have count := s.toSwapTable.size
    rw [← s.pose.left pin,he,s.held,card_singleton] at count
    contradiction
  intro ti
  have e' := pin.symm.trans (s.pose.frozen _ ti)
  exact s.toSwapTable.cone.outside (e'.symm ▸ ti)

theorem active : V (ρ.symm p) = {b,g,x} := (s.fixed _ s.holder).trans (s.pose.left (ρ.apply_symm_apply p))

theorem bare (path : SwapPath v V p m r k σ {h,y}) (slot : V r = {q}) : False := by
  have st := s.toSwapTable
  have paid (j : I) (hj : Other p m j) : v j q ≤ value v j (V j) := by
    simpa only [slot,value,sum_singleton] using path.paid j hj
  exact s.trial.no (bare_return s.trial.nn s.rack path.src slot
    st.rev.six.skip.1 st.rev.six.skip.2
    (fun i => s.highest.best i _ st.wc) (fun i => s.highest.best i _ st.yc)
    le_rfl st.hy paid s.zpaid st.cheap st.ph st.mz path.grant)

theorem mixed_at_m (path : SwapPath v V p m r k σ {h,y}) (slot : V r = {a,u}) :
    value v m {a,u} ≤ v m z := by
  have st := s.toSwapTable
  have nn := s.trial.nn
  apply le_of_not_gt
  intro high
  have new := s.rack.deliver (F' := insert w (insert z {a,u})) path.src path.grant
    (by intro c;rw [slot];simp only [mem_insert,mem_singleton];tauto)
    (by
      intro c hc
      rcases mem_insert.mp hc with eq|eq
      · rw [eq]; simp [st.rev.hy,(st.zn s.highest.label).symm,st.ha,s.toTwoLow.hu]
      rw [mem_singleton.mp eq];simp [st.yw,(st.zn st.yc).symm,st.ay.symm,st.uy.symm])
    (.inr (.inr ⟨h,y,rfl,fun _ => le_rfl,fun j => s.highest.best j _ st.yc⟩))
  have vp : v p z ≤ value v p {z,w} := atom_le nn _ (by simp)
  have ph := st.ph.trans vp
  have mh := st.mh.trans high.le
  apply s.trial.no
  refine new.finish nn {z,w} {a,u}
    (by intro c; simp only [mem_insert,mem_singleton];tauto) ?_
    (st.pz.mono vp) (st.mz.mono high.le)
    (pair_heads nn ((s.highest.best p _ st.ac).trans ph) ((s.highest.best p _ st.uc).trans ph))
    (pair_heads nn high.le ((s.highest.best m _ st.wc).trans mh)) ?_
  · intro c hc
    rcases mem_insert.mp hc with he|he
    · rw [he];simp [st.zn st.ac,st.zn st.uc]
    rw [mem_singleton.mp he];simp [st.rev.ay.symm,st.rev.uy.symm]
  intro i hi
  have h' := (new.paid i hi).1
  exact ⟨pair_heads nn ((s.zpaid i hi).trans (path.grant.gain _ hi))
    ((s.highest.best i _ st.wc).trans h'),
    pair_heads nn ((s.highest.best i _ st.ac).trans h') ((s.highest.best i _ st.uc).trans h')⟩

theorem mixed (path : SwapPath v V p m r k σ {h,y}) (slot : V r = {a,u}) : False := by
  have st := s.toSwapTable
  have price := s.mixed_at_m path slot
  have nn := s.trial.nn
  have make {i : I} {l : ℝ} (core : value v i {a,u} ≤ l) (ag : value v i {a,w} ≤ l)
      (uw : value v i {u,w} ≤ l) : Heads v i (insert w (V r)) l := by
    rw [slot]
    apply pad_heads nn (card_pair st.ua.symm) core
    intro c hc
    rcases mem_insert.mp hc with he|he
    · rwa [he]
    rwa [mem_singleton.mp he]
  apply st.offer s.rack path
  · intro i hi
    have core := path.paid _ hi
    rw [slot] at core
    have aw := s.other i y (mem_insert_of_mem st.ye)
    rw [s.yz,erase_insert_of_ne st.ay,erase_insert (by simp [st.yw])] at aw
    exact make core (aw.trans (s.retain i hi)) ((s.small i hi.1 w st.we).trans (s.floor i hi))
  have low := (s.low m (.inl s.hm)).2
  rw [s.yz] at low
  exact make price ((mono_value nn _ (by simp [insert_subset])).trans (low.le.trans st.mh)) st.rev.y_at_M

theorem supplier (ok : Other p m k) (high : value v k (V k) ≤ value v k {h,y}) :
    ∃ σ, SwapPath v V p m (ρ.symm p) k σ {h,y} := by
  obtain ⟨r,σ,_,path⟩ := swap_path (fun _ hi => hi) (fun _ _ hi _ _ => hi) s.clear ok high
  rcases s.slots _ path.src with hr|hr|⟨q,hq⟩
  · have eq := s.rack.uniq r (ρ.symm p) path.src (s.toSwapTable.cone.away s.holder).1 b
      (by rw [hr];simp) (by rw [s.active];simp)
    exact ⟨σ,eq ▸ path⟩
  · exact (s.mixed path hr).elim
  exact (s.bare path hq).elim

#print axioms supplier

end SwapPost
end EFXNPlusFive.CommonTopMenu
