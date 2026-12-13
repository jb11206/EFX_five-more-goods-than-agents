import EFXNPlusFive.CommonBAlternates
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d : G} {Y : Finset I}


/-- Keep the physical bookkeeping of a switch, paying for the actual new
receipts, rather than demanding that they dominate every intermediate price.
The zero-valued auxiliary record uses only the physical part of Rack.switch;
its prices are not used in the result. -/
theorem paid_switch {L : I → ℝ} (R : Rack v L D p m F B) (hr : Other p m r)
    (fp : σ p = p) (fm : σ m = m)
    (part : ∀ x, (x ∈ F ∨ x ∈ B r) ↔ (x ∈ J ∨ x ∈ D))
    (disj : ∀ x ∈ D, x ∉ J)
    (charge : ∀ i, Other p m i → Pays v L D i (value v i (switched B σ r D i))) :
    Rack v L D p m J (switched B σ r D) := by
  let N := fun (_ : I) (_ : G) => (0 : ℝ)
  have zero (i) (S : Finset G) : value N i S = 0 := by simp [value,N]
  have R0 : Rack N (fun _ => 0) D p m F B := by
    refine ⟨R.sep,R.cover,R.free,R.uniq,?_,fun i _ => ?_⟩
    · intro i io
      rcases R.shape i io with e|e|⟨c,d,e,_,_⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      exact Or.inr (Or.inr ⟨c,d,e,fun _ => le_rfl,fun _ => le_rfl⟩)
    exact ⟨(zero i _).ge,fun _ _ => (zero i _).le.trans (zero i _).ge⟩
  have P := R0.switch hr σ fp fm D J part disj (Or.inl rfl)
    (fun i _ => (zero i _).le.trans (zero i _).ge)
  refine ⟨P.sep,P.cover,P.free,P.uniq,?_,charge⟩
  intro i hi
  by_cases hit : σ i = r
  · exact Or.inl (by simp [switched,hit])
  have inside : Other p m (σ i) :=
    ⟨fun e => hi.1 (σ.injective (e.trans fp.symm)),fun e => hi.2 (σ.injective (e.trans fm.symm))⟩
  simpa [switched,hit] using R.shape _ inside

/-- A finite old-seat chain has a last row qualifying for the new
ticket. The inverse terminal route returns each later seat to its own
original label, while no preceding seat is disturbed. -/
theorem b_terminal {X Good : I → Prop} {R : I → I → Prop}
    (clear : Clear R) (start : ∃ i, X i ∧ Good i)
    (next : ∀ i, X i → i ≠ r → X (σ i) ∧ R i (σ i)) :
    ∃ j τ, X j ∧ Good j ∧ (τ : Equiv.Perm I) j = r ∧
      (∀ i, τ i ≠ i → X i) ∧
      ∀ i, i ≠ j → τ i ≠ i → X (τ i) ∧ σ (τ i) = i ∧ ¬Good i := by
  classical
  let E := fun i j => X i ∧ X j ∧ R i j ∧ σ i = j ∧ ¬ Good j
  have ce : Clear E := by
    intro S hs
    obtain ⟨i,hi,src⟩ := clear S hs
    exact ⟨i,hi,fun j hj e => src _ hj e.2.2.1⟩
  let S := univ.filter (fun i => X i ∧ ∃ l, X l ∧ Good l ∧ Walk E l i)
  have mem (i) : i ∈ S ↔ X i ∧ ∃ l, X l ∧ Good l ∧ Walk E l i :=
    by simp [S]
  have endmem : r ∈ S := by
    by_contra miss
    have sub : S.image σ ⊆ S := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨ix,l,lx,good,path⟩ := (mem i).mp hi
      obtain ⟨sx,old⟩ := next i ix (fun e => miss (e ▸ hi))
      refine (mem _).mpr ⟨sx,?_⟩
      by_cases ready : Good (σ i)
      · exact ⟨_,sx,ready,.refl⟩
      exact ⟨l,lx,good,path.tail ⟨ix,sx,old,rfl,ready⟩⟩
    have eq := eq_of_subset_of_card_le sub (card_image_of_injective S σ.injective).ge
    obtain ⟨i,ix,good⟩ := start
    obtain ⟨l,hl,src⟩ := clear S ⟨i,(mem i).mpr ⟨ix,i,ix,good,.refl⟩⟩
    obtain ⟨w,hw,e⟩ := mem_image.mp (show l ∈ S.image σ by rwa [eq])
    exact src w hw (e ▸ (next w ((mem _).mp hw).1 (fun a => miss (a ▸ hw))).2)
  obtain ⟨_,j,jx,good,path⟩ := (mem _).mp endmem
  obtain ⟨τ,rt⟩ := route ce path
  refine ⟨j,τ.symm,jx,good,τ.symm_apply_eq.mpr rt.endslot.symm,?_,?_⟩
  · intro i moved
    by_cases ij : i = j
    · exact ij.symm ▸ jx
    have back : τ.symm i ≠ r := fun e =>
      ij ((τ.apply_symm_apply i).symm.trans ((congrArg τ e).trans rt.endslot))
    have step := (rt.loose _ back).resolve_left (fun e => moved (e.symm.trans (τ.apply_symm_apply i)))
    simpa only [Equiv.apply_symm_apply] using step.2.1
  intro i ij moved
  have back : τ.symm i ≠ r := fun e =>
    ij ((τ.apply_symm_apply i).symm.trans ((congrArg τ e).trans rt.endslot))
  have step := (rt.loose _ back).resolve_left (fun e => moved (e.symm.trans (τ.apply_symm_apply i)))
  exact ⟨step.1,by simpa only [Equiv.apply_symm_apply] using step.2.2.2⟩

namespace BWinner
variable (s : BWinner v C rank O p t m k h u g a b z y A σ)
include s

theorem guardD : Early.Guarded v A (insert g (O t)) := by
  intro i x hx
  rcases mem_insert.mp hx with rfl|xt
  · rw [erase_insert s.gt]
    exact (s.tsource i).trans (s.pose.rise i)
  rw [erase_insert_of_ne (show g ≠ x from fun e => s.gt (e.symm ▸ xt))]
  exact s.all_alts xt i

theorem change :
    ∃ j τ, Zone v O p t m j ∧ v j h ≤ value v j (insert g (O t)) ∧
      (τ : Equiv.Perm I) j = σ.symm p ∧ τ p = p ∧ τ m = m ∧
      ∀ i, i ≠ j → τ i ≠ i → Zone v O p t m (τ i) ∧ σ (τ i) = i ∧
        ¬ v i h ≤ value v i (insert g (O t)) := by
  let X (i) := Zone v O p t m i ∧ σ i ≠ i
  let Good (i) := v i h ≤ value v i (insert g (O t))
  have start : ∃ i, X i ∧ Good i := by
    obtain ⟨i,x,xt,strict⟩ := s.gstrict
    have ready : Good i :=
      (s.paid.paid i h s.highest.label).trans
        (strict.le.trans (mono_value s.trial.nn i (by simp [insert_subset,xt])))
    have out : ¬ Home v O t i := by
      intro hi
      exact strict.not_ge (by simpa only [s.pose.home i hi] using s.keep x xt i)
    have ip : i ≠ p := fun e => s.low.not_ge (e ▸ ready)
    have im : i ≠ m := fun e => out (e.symm ▸ s.hm)
    refine ⟨i,⟨⟨out,ip,im⟩,?_⟩,ready⟩
    intro eq
    have ok := s.pose.aside (show σ i ≠ p from by rw [eq];exact ip) (show σ i ≠ m from by rw [eq];exact im)
    exact strict.not_ge (by simpa only [ok,eq] using s.keep x xt i)
  have next (i) (hi : X i) (ne : i ≠ σ.symm p) : X (σ i) ∧ Arc v O i (σ i) := by
    have ip : σ i ≠ p := fun e => ne (σ.eq_symm_apply.mpr e)
    have out := s.pose.frozen.out hi.1.1
    have im : σ i ≠ m := fun e => out (e.symm ▸ s.hm)
    refine ⟨⟨⟨out,ip,im⟩,fun e => hi.2 (σ.injective e)⟩,?_⟩
    have actual := s.pose.aside ip im
    rw [show Arc v O i (σ i) = (value v i (O i) < value v i (O (σ i))) from rfl,← actual]
    rcases s.pose.more i with eq|lt
    · obtain ⟨q,_,eq'⟩ := s.pose.aside_mem s.paid hi.1.1 ip im
      exact (hi.2 (s.paid.unique _ _ q (by rw [← actual,eq'];simp) (by rw [← eq,eq'];simp))).elim
    exact lt
  obtain ⟨j,τ,hj,ready,last,move,edges⟩ := b_terminal s.trial.clear start next
  exact ⟨j,τ,hj.1,ready,last,by_contra (fun ne => (move p ne).1.2.1 rfl),
    by_contra (fun ne => (move m ne).1.2.2 rfl),
    fun i ij ne => ⟨(edges i ij ne).1.1,(edges i ij ne).2⟩⟩
end BWinner
#print axioms BWinner.change
end EFXNPlusFive.CommonTopMenu
