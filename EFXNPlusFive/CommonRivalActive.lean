import EFXNPlusFive.CommonRivalBase

/-! A request supplied by the deposited source frees the actual
opposite triple. The old t price is restored before the last path
delivers it, so every row, including t, funds the exposed label. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}
variable {V : I → Finset G} {l n o : I} {f L pad : G} {π : Equiv.Perm I}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0


theorem transit_active (cp : c ∈ O p) (ep : e ∈ O p) (ce : c ≠ e)
    (path : Walk (Transit v A p t m) i l) (bid : value v l (A l) ≤ value v l {c,u}) :
    False := by
  obtain ⟨V,rack,vt,same⟩ := R0.high_rack
  have oi := R0.x_off R0.xi
  have active := (same i oi.2).trans (R0.pose.left R0.slot)
  obtain ⟨π,run,ft,stable⟩ := R0.transit_move same R0.xi path bid
  let W := switched V π i {c,u}
  let D := Alt O t g x
  let E := insert w (insert e D)
  have xparts := R0.toTwoLow.alt_parts R0.xt
  have sub : D ⊆ C := xparts.swap.core_middle
  have epool : e ∉ D := fun ed => xparts.pt e ed (mem_insert_of_mem ep)
  have xpool : x ∉ D := fun xd => xparts.pt x xd (mem_insert_self ..)
  have xe := (R0.distinct_pt ep R0.xt).symm
  have xw : x ≠ w := fun eq => R0.wc (eq ▸ R0.tc R0.xt)
  have hold (d) (od : Other p m d) (dt : d ≠ t) : value v d (A d) ≤ value v d (W d) := by
    rw [←same d dt];exact run.gain d od
  have rack' : Rack v (fun d => v d h) D p m (insert x E) W := by
    apply rack.reticket oi.1 π run.fp run.fm {c,u} (insert x E)
    · intro d
      have pair : ({a,b} : Finset G) = {c,e} := by
        rw [←R0.pp];symm
        apply eq_of_subset_of_card_le _ (R0.pair.le.trans (card_pair ce).ge)
        exact insert_subset cp (singleton_subset_iff.mpr ep)
      have stock : ({w,a,b,z,u} : Finset G) = {w,c,e,z,u} := by
        rw [show ({w,a,b,z,u} : Finset G) = insert w (insert z (insert u {a,b})) by
          ext;simp only [mem_insert,mem_singleton,or_comm,or_left_comm],pair]
        ext;simp only [mem_insert,mem_singleton,or_comm,or_left_comm]
      rw [active,stock]
      simp only [E,D,R0.alt_eq,R0.swap.alt_eq,mem_insert,mem_singleton,or_comm,or_left_comm]
    · intro d hd
      have dc : d ∈ C := (insert_subset (R0.pc cp) (singleton_subset_iff.mpr R0.uc)) hd
      have dw : d ≠ w := fun eq => R0.wc (eq ▸ dc)
      rcases mem_insert.mp hd with eq|eq
      · have no : c ∉ D := fun cd => xparts.pt _ cd (mem_insert_of_mem cp)
        subst d
        simp [E,R0.distinct_pt cp R0.xt,dw,ce,no]
      rw [mem_singleton] at eq
      subst d
      have no : u ∉ D := fun ud => xparts.ph _ ud R0.toTwoLow.at_u
      have ux : u ≠ x := fun eq => xparts.th _ (mem_insert_self ..) (eq ▸ R0.toTwoLow.at_u)
      simp [E,ux,dw,(R0.distinct_pu ep).symm,no]
    · exact .inr (.inr ⟨c,u,rfl,fun d => R0.highest.best d c (R0.pc cp),fun d => R0.highest.best d u R0.uc⟩)
    · intro n on' ne
      right
      apply (rack.shape n on').resolve_left
      intro eq
      have gg : g ∈ Alt O t g z := mem_insert_self ..
      exact ne (rack.uniq _ _ on' oi.1 g (eq.symm ▸ gg) (active.symm ▸ gg))
    · intro n on'
      by_cases nt : n = t
      · subst n
        rw [show switched V π i {c,u} t = {h} from ft.trans vt,
          show value v t {h} = v t h by simp [value]]
        exact heads_of_ge R0.trial.nn (R0.low R0.xt R0.second.pose .refl).1.le
      exact Heads.raise (R0.alt_heads R0.xt n) ((R0.pose.rise n).trans (hold n on' nt))
    exact run.gain
  have nx : x ∉ E := by simp [E,xw,xe,xpool]
  obtain ⟨U,ready,off,gain⟩ := R0.plus_spoke R0.xt R0.second.t_bound.le rack' (ft.trans vt) nx hold
  have fixed (n) (nx : InX v O p t n) (no : ¬ Walk (XArrow v O A p t) i n) : U n = A n :=
    (off n (R0.x_off nx).2).trans (stable n nx no)
  obtain ⟨s,L,src⟩ := R0.cut
  have os := R0.x_off src.outside
  have ns : ¬ Walk (XArrow v O A p t) i s := fun way => R0.separated' (way.trans src.path)
  have bare : U s = {L} := (fixed s src.outside ns).trans src.bare
  obtain ⟨ψ,next⟩ := R0.x_late_delivery fixed src.outside src.path R0.separated' R0.live.le
  have done : Rack v (fun d => v d h) D p m {w,L,e} (switched U ψ s D) := by
    apply ready.deliver os.1 next
    · intro d;rw [bare]
      simp only [E,D,Alt,mem_insert,mem_singleton,or_assoc,or_left_comm,or_comm]
    · intro d hd
      have dc := sub hd
      simp only [mem_insert,mem_singleton]
      exact fun bad => bad.elim (fun eq => R0.wc (eq ▸ dc))
        (fun h' => h'.elim (fun eq => src.free (eq ▸ dc)) (fun eq => epool (eq ▸ hd)))
    exact .inl rfl
  exact R0.two_way done (R0.pc ep) src.free (R0.different_label src.outside src.bare)
    (fun d od => (gain d od).trans (next.gain d od)) src.pay src.cut
    (R0.alt_heads R0.xt p) (Heads.raise R0.second.m_bound R0.mh)

end Rivals
#print axioms Rivals.transit_active
end
end EFXNPlusFive.CommonTopMenu
