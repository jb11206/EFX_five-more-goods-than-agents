import EFXNPlusFive.CommonHighFold

/-! In the only possible second request, the whole discharged arm
pair is present. It leaves exactly one pad and the current ticket
is an actual pair. The second active supply therefore closes by the
same price squeeze, with that pad adjoined to the current pair. -/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q T J R M : Finset G} {O A B D : I → Finset G}
  {h u g a b x y z : G} {p t m k i j r : I} {rank : I → ℕ} {σ τ : Equiv.Perm I}

namespace First
variable (s : First v C rank O p t m k h u g a b A σ J B τ)
include s

theorem shape (d : Fold (O t) b J R) (sub : Q ⊂ ({a,g} ∪ R))
    (bid : value v i (B i) < value v i Q) :
    ∃ x y, x ≠ y ∧ R = {x,y} ∧ Q = {x,a,g} := by
  obtain ⟨wa,_,wg⟩ := s.release d.rsub d.dis
  have no (U : Finset G) (wu : Whole v B U) (qs : Q ⊆ U) : False :=
    not_lt_of_ge ((mono_value s.trial.nn i qs).trans (wu i)) bid
  have qa : a ∈ Q := by
    by_contra miss
    apply no _ (wg.up s.award.pose.rise)
    intro z hz
    rcases mem_union.mp (sub.le hz) with ag|zr
    · exact mem_insert.mpr (.inl (mem_singleton.mp ((mem_insert.mp ag).resolve_left
        (fun e => miss (e ▸ hz)))))
    exact mem_insert_of_mem zr
  have qg : g ∈ Q := by
    by_contra miss
    apply no _ (wa.up s.award.pose.rise)
    intro z hz
    rcases mem_union.mp (sub.le hz) with ag|zr
    · exact mem_insert.mpr (.inl ((mem_insert.mp ag).resolve_right
        (fun e => miss ((mem_singleton.mp e) ▸ hz))))
    exact mem_insert_of_mem zr
  have aq : ({a,g} : Finset G) ⊆ Q := insert_subset qa (singleton_subset_iff.mpr qg)
  obtain ⟨x,xq,xa⟩ := not_subset.mp (no _ s.paid_a)
  have xr := (mem_union.mp (sub.le xq)).resolve_left xa
  obtain ⟨y,yp,yq⟩ := not_subset.mp sub.2
  have yr := (mem_union.mp yp).resolve_left (fun h' => yq (aq h'))
  have xy : x ≠ y := fun e => yq (e ▸ xq)
  have size : R.card ≤ 2 := by
    have := s.award.width
    have eq := d.count
    rw [s.triple] at eq
    omega
  have eq : R = {x,y} := (eq_of_subset_of_card_le
    (insert_subset xr (singleton_subset_iff.mpr yr)) (by rw [card_pair xy];exact size)).symm
  refine ⟨x,y,xy,eq,Subset.antisymm ?_ (insert_subset xq aq)⟩
  intro z hz
  rcases mem_union.mp (sub.le hz) with ag|zr
  · exact mem_insert_of_mem ag
  rw [eq] at zr
  exact mem_insert.mpr (.inl ((mem_insert.mp zr).resolve_right
    (fun e => yq ((mem_singleton.mp e) ▸ hz))))

theorem reduced (d : Fold (O t) b J ({x,y} : Finset G)) (xy : x ≠ y) :
    J.card = 2 ∧ y ∉ ({x,a,g} : Finset G) ∧
    Parts C J (insert y {x,a,g}) (O m) ∧ Stock C J {x,a,g} (O m) y := by
  have cnt := d.count
  rw [card_pair xy,s.triple] at cnt
  have jc : J.card = 2 := by omega
  have yt := d.rsub (show y ∈ ({x,y} : Finset G) by simp)
  have ya : y ≠ a := fun e => s.at' (e ▸ yt)
  have yg := s.xg yt
  have nx : y ∉ ({x,a,g} : Finset G) := by simp [xy.symm,ya,yg]
  have pts := s.new_parts d
  rw [show ({a,g} ∪ ({x,y} : Finset G)) = insert y {x,a,g} by ext z; simp; tauto] at pts
  have card : 2 ≤ ({x,a,g} : Finset G).card :=
    (card_pair s.ac).ge.trans (card_le_card (subset_insert _ _))
  have ss : ({x,a,g} : Finset G) ⊂ insert y {x,a,g} :=
    ⟨subset_insert _ _,fun back => nx (back (mem_insert_self _ _))⟩
  exact ⟨jc,nx,pts,s.setup.stock pts jc.ge ss card (mem_insert_self _ _) nx⟩

theorem padded_guard (d : Fold (O t) b J ({x,y} : Finset G)) (xy : x ≠ y)
    (whole : Whole v B J) : Early.Guarded v B (insert y J) := by
  have wb := (s.release d.rsub d.dis).2.1
  have yt := d.rsub (show y ∈ ({x,y} : Finset G) by simp)
  intro i
  apply pad_heads s.trial.nn (s.reduced d xy).1 (whole i)
  intro z zj
  apply le_trans _ (s.award.pose.rise i)
  rcases mem_insert.mp (d.jsub zj) with zb|zt
  · rw [zb]
    exact (mono_value s.trial.nn _ (by simp : ({b,y} : Finset G) ⊆ insert b {x,y})).trans (wb i)
  exact (mono_value s.trial.nn _
    (insert_subset zt (singleton_subset_iff.mpr yt))).trans (s.tsource i)

theorem active_end (d : Fold (O t) b J ({x,y} : Finset G)) (xy : x ≠ y)
    (pay : Early.Guarded v B {x,a,g}) (src : OuterSource v O p B r)
    (move : Slide v O p B D r {x,a,g}) (active : τ r = t) : Low v k h a b g := by
  obtain ⟨jc,fresh,pts,stock⟩ := s.reduced d xy
  have held := s.award.pose.left active
  have paid := s.padded_guard d xy (s.new_home.source s.award.pose.home src held)
  obtain ⟨ρ,pose⟩ := s.award.pose.shift_left active move
  have inc : value v r (B r) ≤ value v r (insert y J) :=
    mono_value s.trial.nn _ (by rw [held]; exact subset_insert _ _)
  have high := ((s.setup.cap r).trans (s.award.pose.rise r)).trans inc
  obtain ⟨pl,jl⟩ := s.setup.full_low pose (pts.back fresh)
    (guard_up pay move.better.rise) (guard_up paid move.better.rise)
    ⟨r,high,fun w hw => (pay r w hw).trans inc⟩
    (.inr ⟨B,s.setup.prior s.award.pose stock jc pay⟩) k s.path
  have folded := d.two rfl xy
  apply folded.squeeze_all s.trial.nn s.ab s.bc s.at' s.gt s.high jl
  rw [show ({a,g} ∪ ({x} : Finset G)) = {x,a,g} by ext z;simp;tauto]
  exact pl

end First
#print axioms First.active_end
end EFXNPlusFive.CommonHigh
