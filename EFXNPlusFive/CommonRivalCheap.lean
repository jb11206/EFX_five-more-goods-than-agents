import EFXNPlusFive.CommonRivalSpare

/-! A source affordable at t gives a genuine singleton-plus-spare
terminal search. All prices are re-established at the new holder. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W V : I → Finset G} {C P T M J K U D N : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d l : I} {σ τ ρ : Equiv.Perm I}

variable {α f : G} {n : I}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem Switch.cheap_exit (turn : R0.Switch V ρ d)
    (ta : value v t (O t) ≤ value v t {a,u})
    (os : OffThree p t m s) (bare : V s = {α})
    (qs : ∀ i, OffThree p t m i → v i α ≤ value v i (V i))
    (path : Walk (OnSide (OffThree p t m) (Arc v V)) s n)
    (eq : ({z,y} : Finset G) = {f,e}) (bid : value v n (V n) ≤ value v n {h,f})
    (st : v t α ≤ value v t {a,u}) : False := by
  obtain ⟨W,rack,gain,core⟩ := Switch.high_move R0 turn os bare path eq bid
  obtain ⟨parts,other,ec⟩ := Switch.pad_parts R0 turn os bare eq
  have nn := R0.trial.nn
  have ordinary : Regular v (fun i => v i h) {b,x,g} {a,u} := R0.ordinary_A
  have payT := (R0.j_pay_at t).mono ta
  have qe (i) := R0.highest.best i e ec
  have price_m : v m α ≤ v m w := by
    apply le_of_not_gt
    intro high
    have p_pay := ((R0.j_pay_at p).mono R0.price.le).mono (atom_le nn p (mem_insert_self w {e}))
    have m_pay : Pays v (fun i => v i h) {b,x,g} m (value v m {α}) := by
      rw [value,sum_singleton];exact R0.j_pay_m.mono high.le
    have pt : v t w ≤ value v t {a,u} := (R0.quiet t (distinct R0.paid).1.symm).trans ta
    have mp : v m w ≤ value v m {α} := by rw [value,sum_singleton];exact high.le
    apply R0.trial.no
    apply rack.finish nn {w,e} {α} {a,u} other p_pay m_pay payT
      ⟨bare_heads ((nn p h).trans p_pay.1),Wake.normal nn ordinary p_pay⟩
      ⟨pair_heads nn mp ((qe m).trans m_pay.1),Wake.normal nn ordinary m_pay⟩
      ⟨pair_heads nn pt ((qe t).trans payT.1),bare_heads ((nn t h).trans payT.1)⟩
    intro r or' rt
    have cur := rack.paid r or' rt
    have pw := (R0.quiet _ or'.1).trans ((turn.pose.rise r).trans (gain r))
    exact ⟨pair_heads nn pw ((qe r).trans cur.1),
      bare_heads ((nn _ h).trans cur.1),Wake.normal nn ordinary cur⟩
  have mp : Heads v m {α,e} (v m w) := pair_heads nn price_m ((qe _).trans R0.mh)
  have arena := Wake.arena rack nn parts (.inr (.inl ⟨w,rfl⟩)) ordinary
    (by rw [value,sum_singleton];exact ⟨R0.j_pay_m,mp⟩)
    ⟨payT,pair_heads nn st ((qe _).trans payT.1)⟩
    (fun i oi => pair_heads nn ((qs i oi).trans (gain i))
      ((qe i).trans (rack.paid i oi.1 oi.2).1))
  let Z := board W p t m {α,e} {a,u} {w}
  have af := Switch.real_bare R0 turn os bare
  have slots (j) (cj : Z j ⊆ C) : j = t ∨ Z j = {b,x,g} ∨ Z j = {h,f} := by
    by_cases jt : j=t
    · exact .inl jt
    by_cases jp : j=p
    · exact (af (cj (by simp [Z,board,jp]))).elim
    by_cases jm : j=m
    · exact (R0.wc (cj (by simp [Z,board,jm,(distinct R0.paid).2.1.symm,
        (distinct R0.paid).2.2.symm]))).elim
    have old : Z j = W j := by simp [Z,board,jp,jt,jm]
    rw [old] at cj ⊢
    exact .inr (core j ⟨⟨jp,jm⟩,jt⟩ cj)
  obtain ⟨⟨r,old,out⟩,price⟩ := Wake.boundary R0.trial arena R0.j_pay_at R0.tsource af
    (by simp [board]) (by simp) (mem_insert_self h {f}) slots
  have inside : Home v O t r := by_contra fun off => out (R0.origin off)
  have or' : r ∉ ({p,t,m} : Finset I) := fun mem =>
    af ((R0.paid.active r mem).2 (by rw [old];simp))
  simp only [mem_insert,mem_singleton,not_or] at or'
  have sr : s = r := by
    have same : V r = {α} := (turn.pose.home _ inside).trans old
    exact (Switch.z_rack R0 turn).uniq s r os.1 ⟨or'.1,or'.2.2⟩ os.2 or'.2.1 α
      (by rw [bare];simp) (by rw [same];simp)
  have old_pay (j) (outside : ¬ Home v O t j) : v j α ≤ value v j (O j) := by
    apply le_of_not_gt
    intro wish
    exact out ((R0.origin outside).tail (show Arrow v O j r by
      simpa only [Arrow,old,value,sum_singleton] using wish))
  have sp := price.le.trans (max_le_max (atom_le nn _ (mem_insert_self h {z})) le_rfl)
  exact Switch.padded R0 turn ta
    (show InsideY v O t m s from sr.symm ▸ (show InsideY v O t m r from ⟨inside,or'.2⟩))
    bare qs old_pay price_m st sp

end Rivals
#print axioms Rivals.Switch.cheap_exit
end
end EFXNPlusFive.CommonTopMenu

