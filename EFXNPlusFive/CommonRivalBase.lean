import EFXNPlusFive.CommonRivalTransit
import EFXNPlusFive.CommonRivalHigh

/-! Restore the old t price by putting back the absent spoke, then
finish with a two-way split of the two physical singleton donors. -/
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


theorem plus_spoke (ft : f ∈ O t) (tb : value v t (O t) ≤ value v t {h,f})
    (rack : Rack v (fun d => v d h) J p m (insert f E) V) (vt : V t = {h})
    (fresh : f ∉ E)
    (hold : ∀ d, Other p m d → d ≠ t → value v d (A d) ≤ value v d (V d)) :
    ∃ W, Rack v (fun d => v d h) J p m E W ∧
      (∀ d, d ≠ t → W d = V d) ∧ (∀ d, Other p m d → value v d (A d) ≤ value v d (W d)) := by
  obtain ⟨pt,_,tm⟩ := distinct R0.paid
  have tother : Other p m t := ⟨pt.symm,tm⟩
  have nh : h ∉ E := fun e' => rack.free t tother h (by rw [vt]; simp) (mem_insert_of_mem e')
  let W := switched V (Equiv.refl I) t {h,f}
  have same (n) (ne : n ≠ t) : W n = V n := by simp [W,switched,ne]
  have high : W t = {h,f} := by simp [W,switched]
  have own (n) : value v n (V n) ≤ value v n (W n) := by
    by_cases nt : n = t
    · rw [nt,vt,high];apply mono_value R0.trial.nn;simp
    rw [same n nt]
  refine ⟨W,?_,same,?_⟩
  · apply rack.switch tother (Equiv.refl I) rfl rfl {h,f} E _ _ _ (fun n _ => own n)
    · intro d;rw [vt];simp only [mem_insert,mem_singleton];tauto
    · intro d hd;rcases mem_insert.mp hd with eq|eq
      · rwa [eq]
      rwa [mem_singleton.mp eq]
    exact .inr (.inr ⟨h,f,rfl,fun _ => le_rfl,fun d => R0.highest.best d f (R0.tc ft)⟩)
  intro d od
  by_cases dt : d = t
  · rw [dt,high,R0.pose.home t .refl];exact tb
  exact (hold d od dt).trans (own d)

theorem different_label (sx : InX v O p t s) (bare : A s = {L}) : w ≠ L := by
  intro eq
  have atP : A p = {L} := eq ▸ R0.bare
  have st := (R0.x_off sx).2
  have pt := (distinct R0.paid).1
  have unique := R0.pose.full R0.paid (R0.toTwoLow.alt_parts R0.zt)
  exact sx.1 (unique.2 s p L
    (by simp [Function.update_of_ne st,bare]) (by simp [Function.update_of_ne pt,atP]))

theorem transit_base (cp : c ∈ O p) (ep : e ∈ O p) (ce : c ≠ e)
    (sx : InX v O p t s) (si : s ≠ i) (bare : A s = {L}) (lc : L ∉ C)
    (paidL : ∀ d, d ≠ p → v d L ≤ value v d (A d))
    (path : Walk (Transit v A p t m) s l) (bid : value v l (A l) ≤ value v l {c,u}) :
    False := by
  have pp : O p = {c,e} := by
    symm
    apply eq_of_subset_of_card_le _ (R0.pair.le.trans (card_pair ce).ge)
    exact insert_subset cp (singleton_subset_iff.mpr ep)
  obtain ⟨V,rack,vt,same⟩ := R0.high_rack
  have os := R0.x_off sx
  obtain ⟨π,run,ft,_⟩ := R0.transit_move same sx path bid
  let W := switched V π s {c,u}
  have wz : w ≠ z := fun eq => R0.wc (eq.symm ▸ R0.tc R0.zt)
  have wl := R0.different_label sx bare
  have ez := R0.distinct_pt ep R0.zt
  have lz : L ≠ z := fun eq => lc (eq.symm ▸ R0.tc R0.zt)
  have rack' : Rack v (fun d => v d h) (Alt O t g z) p m {z,w,L,e} W := by
    apply rack.deliver os.1 run
    · intro d;rw [same s os.2,bare]
      have pair : d ∈ ({a,b} : Finset G) ↔ d ∈ ({c,e} : Finset G) := by rw [←R0.pp,pp]
      simp only [mem_insert,mem_singleton] at pair ⊢
      tauto
    · intro d hd
      have dc : d ∈ C := (insert_subset (R0.pc cp) (singleton_subset_iff.mpr R0.uc)) hd
      have dw : d ≠ w := fun eq => R0.wc (eq ▸ dc)
      have dl : d ≠ L := fun eq => lc (eq ▸ dc)
      have dz : d ≠ z := by
        rcases mem_insert.mp hd with eq|eq
        · rw [eq];exact R0.distinct_pt cp R0.zt
        rw [mem_singleton.mp eq]
        exact fun eq => (distinct R0.paid).2.2 (R0.paid.unique t m _ R0.zt (eq ▸ R0.toTwoLow.at_u))
      have de : d ≠ e := by
        rcases mem_insert.mp hd with eq|eq
        · rw [eq];exact ce
        rw [mem_singleton.mp eq];exact (R0.distinct_pu ep).symm
      simp [dz,dw,dl,de]
    exact .inr (.inr ⟨c,u,rfl,fun d => R0.highest.best d c (R0.pc cp),fun d => R0.highest.best d u R0.uc⟩)
  obtain ⟨_,finish,_,gain⟩ := R0.plus_spoke R0.zt R0.t_bound.le rack' (ft.trans vt)
    (by simp [wz.symm,lz.symm,ez.symm]) (fun d od dt => by rw [←same d dt];exact run.gain d od)
  exact R0.two_way finish (R0.pc ep) lc wl gain paidL (R0.cut_price R0.slot sx si bare paidL)
    (R0.alt_heads R0.zt p) (Heads.raise R0.m_bound R0.mh)

end Rivals
#print axioms Rivals.plus_spoke
#print axioms Rivals.transit_base
end
end EFXNPlusFive.CommonTopMenu
