import EFXNPlusFive.CommonRivalNoMix

/-! Exchange a real bare source in Y for a high pair, under either
of the two exterior boards. No old exterior prices are transplanted. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}
variable {V : I → Finset G} {l n o : I} {f L pad : G} {π : Equiv.Perm I}
variable {D U T : Finset G} {α : G} {ρ : Equiv.Perm I}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0


theorem y_exchange (rack : ThreeRack v h D p t m U V)
    (part : Parts U E {w} {h,f}) (still : Still v O t V)
    (ft : f ∈ O t) (src : InsideY v O t m s) (bare : O s = {α})
    (path : Walk (YArrow v O t m) s n) (bid : value v n (O n) ≤ value v n {h,f}) :
    ∃ W, ThreeRack v h D p t m (insert α (insert w E)) W ∧
      Parts (insert α (insert w E)) E {w} {α} ∧
      (∀ r, InX v O p t r → W r = V r) ∧
      (∀ r, OffThree p t m r → value v r (V r) ≤ value v r (W r)) := by
  obtain ⟨π,rt⟩ := route (Starting.y_clear R0.toTwoLow) path
  have inY (l) (way : Walk (YArrow v O t m) s l) : InsideY v O t m l := by
    induction way with
    | refl => exact src
    | tail _ e => exact e.2.1
  have fix (l) (out : ¬ InsideY v O t m l) : π l = l :=
    by_contra fun e' => out (inY _ (rt.along l e').1)
  have old := (still s src.1).trans bare
  have os := R0.y_off src
  have free := rack.free s os.1 os.2 α (by rw [old];simp)
  have outside (l) (out : ¬ InsideY v O t m l) : switched V π s {h,f} l = V l := by
    have ne : l ≠ s := fun e' => out (e'.symm ▸ src)
    simp [switched,fix l out,ne]
  have up (l) (_ : OffThree p t m l) : value v l (V l) ≤ value v l (switched V π s {h,f} l) := by
    by_cases ne : l = n
    · subst l
      rw [still n (inY n path).1]
      simpa [switched,rt.endslot] using bid
    have hit : π l ≠ s := fun e' => ne (π.injective (e'.trans rt.endslot.symm))
    rw [switched,ite_eq_right hit]
    rcases rt.loose l ne with eq|edge
    · rw [eq]
    rw [still l edge.1.1,still _ edge.2.1.1]
    exact edge.2.2.le
  refine ⟨_,?_,?_,fun l lx => outside l (fun yl => lx.2 yl.1),up⟩
  · apply rack.switch os π (fix p (fun pp => R0.outside pp.1))
      (fix m (fun im => im.2.2 rfl)) (fix t (fun it => it.2.1 rfl))
      {h,f} _ _ _ _ up
    · intro r; rw [old,part.cover]
      simp only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc]
    · intro r hr extra
      rcases mem_insert.mp extra with eq|extra
      · exact free (eq ▸ part.core_right hr)
      rcases mem_insert.mp extra with eq|re
      · exact part.th _ (mem_singleton.mpr eq) hr
      exact part.ph _ re hr
    exact .inr (.inr ⟨h,f,rfl,fun _ => le_rfl,fun l => R0.highest.best l _ (R0.tc ft)⟩)
  refine ⟨?_,part.pt,?_,?_⟩
  · intro r;simp only [mem_insert,mem_singleton,or_assoc,or_comm,or_left_comm]
  · intro r hr hα;exact free ((mem_singleton.mp hα) ▸ part.swap.core_middle hr)
  intro r hr hα;exact free ((mem_singleton.mp hα) ▸ part.core_middle hr)

theorem e_parts : Parts ({w,a,u,h,z,b} : Finset G) (insert u (O p)) {w} {h,z} := by
  have sub : insert u (O p) ⊆ C := insert_subset R0.uc (R0.paid.active p (by simp)).2
  have hi : ({h,z} : Finset G) ⊆ C := insert_subset R0.highest.label (singleton_subset_iff.mpr (R0.tc R0.zt))
  refine ⟨?_,fun _ hr hw => R0.wc ((mem_singleton.mp hw) ▸ sub hr),?_,
    fun _ hw hr => R0.wc ((mem_singleton.mp hw) ▸ hi hr)⟩
  · intro r;rw [R0.pp];simp only [mem_insert,mem_singleton,or_comm,or_left_comm]
  intro r hr rh
  have old := R0.toTwoLow.pad_parts
  rcases mem_insert.mp rh with eq|eq
  · exact old.ph _ hr (mem_insert.mpr (.inl eq))
  exact old.pt _ hr ((mem_singleton.mp eq).symm ▸ R0.zt)

theorem Switch.dear_z (_turn : R0.Switch V ρ d) (prot : R0.Protection)
    (noA : ∀ r, InsideY v O t m r → value v r {a,u} ≤ value v r (O r))
    (src : InsideY v O t m s) (bare : O s = {α})
    (dear : value v t {a,u} < v t α) (path : Walk (YArrow v O t m) s n)
    (bid : value v n (O n) ≤ value v n {h,z}) : False := by
  obtain ⟨W,rack,part,_,up⟩ := R0.y_exchange R0.z_alt R0.e_parts R0.pose.home R0.zt src bare path bid
  have tz := R0.nomix_t prot noA
  have gain := R0.t_bound.le.trans (tz.trans dear.le)
  have p_cap := (R0.setup.cap p).trans (mono_value R0.trial.nn p (subset_insert u (O p)))
  have bareH (i) (S : Finset G) (e : G) : Heads v i {e} (value v i S) :=
    bare_heads (sum_nonneg fun _ _ => R0.trial.nn _ _)
  apply R0.trial.no
  refine rack.finish R0.trial.nn (insert u (O p)) {w} {α} part
    ⟨p_cap,Heads.raise R0.p_bound p_cap⟩ ?_ ?_
    ⟨bareH _ _ _,bareH _ _ _⟩ ?_ ?_
    (fun l ol lt => ⟨Heads.raise (R0.nomix_E prot noA ⟨ol,lt⟩) (up l ⟨ol,lt⟩),bareH _ _ _,bareH _ _ _⟩)
  · rw [show value v m {w} = v m w by simp [value]]
    exact ⟨R0.mh,Heads.raise R0.m_bound R0.mh⟩
  · rw [show value v t {α} = v t α by simp [value]]
    exact ⟨(R0.setup.cap t).trans gain,Heads.raise (R0.alt_heads R0.zt t) gain⟩
  · exact ⟨by simpa only [value,sum_singleton] using prot.he,bareH _ _ _⟩
  refine ⟨?_,bareH _ _ _⟩
  rw [show value v t {α} = v t α by simp [value]]
  apply pad_heads R0.trial.nn R0.pair ((R0.psource t).trans gain)
  intro c cp
  rw [R0.pp] at cp
  rcases mem_insert.mp cp with eq|eq
  · rw [eq];exact dear.le
  rw [mem_singleton.mp eq];exact (prot.other t .refl).trans gain

theorem Switch.dear_y (turn : R0.Switch V ρ d) (prot : R0.Protection)
    (noA : ∀ r, InsideY v O t m r → value v r {a,u} ≤ value v r (O r))
    (src : InsideY v O t m s) (bare : O s = {α})
    (dear : value v t {a,u} < v t α) (path : Walk (YArrow v O t m) s n)
    (bid : value v n (O n) ≤ value v n {h,y})
    (hz : ∀ r, OffThree p t m r → value v r {h,z} ≤ value v r (V r)) : False := by
  obtain ⟨W,rack,part,same,up⟩ := R0.y_exchange (Switch.z_rack R0 turn) R0.n_parts
    turn.pose.home R0.yt src bare path bid
  exact Switch.n_terminal R0 turn prot noA hz rack same up part (.inr (.inl ⟨α,rfl⟩))
    (by simpa only [value,sum_singleton] using dear.le)

end Rivals
#print axioms Rivals.Switch.dear_z
#print axioms Rivals.Switch.dear_y
end
end EFXNPlusFive.CommonTopMenu
