import EFXNPlusFive.CommonInnerGReturn
import EFXNPlusFive.CommonPlainTest
import EFXNPlusFive.CommonMustActive

/-! On the fixed-sponsor G market, every other admitted G pair is
paid. An active-supplied improvement would contradict maximality;
a bare supplier can instead be sold the dominating h-pair and the
verified three-price returns give a paid-four contradiction. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A B : I → Finset G} {C P Q U : Finset G}
variable {p t m r j k : I} {rank : I → ℕ} {h u g y c e z x : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem slide_private (pose : Pose v O p t m P (O m) A σ)
    (hm : Home v O t m) (pc : P ⊆ C) (rp : r ≠ p)
    (old : A p = {z}) (priv : ∀ j, j ≠ p → v j z ≤ value v j (O j))
    (step : Slide v O t A B r Q) :
    B p = {z} := by
  have pout : ¬ Home v O t p := fun ht =>
    (distinct s.paid).1 (s.psource.no_entry ht).symm
  have inv := pose.outer_inventory s.paid pout hm pc
  obtain ⟨τ,fix,eq⟩ := step.route
  let l := τ.symm p
  have endP : τ l = p := τ.apply_symm_apply p
  have lo : ¬ Home v O t l := fun yes => pout (((fix _ yes).symm.trans endP) ▸ yes)
  have bl : B l = {z} := by rw [eq,Function.comp_apply,endP,Function.update_of_ne rp.symm,old]
  have lp : l = p := by
    by_contra ne
    have paid := (priv l ne).trans (pose.rise l)
    rcases step.better l with eq|strict
    · exact ne (inv.unique l p lo pout z (by simp [← eq,bl]) (by simp [old]))
    exact (not_lt_of_ge paid) (by simpa only [bl,value,sum_singleton] using strict)
  exact lp ▸ bl

theorem g_admitted_other_paid (pose : Pose v O p t m {y,g} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (yt : y ∈ O t) (xt : x ∈ O t) (xy : x ≠ y)
    (hm : Home v O t m) (hk : Home v O t k) (bid : value v k (O k) < value v k {c,u})
    (bare : A p = {z}) (zC : z ∉ C) (priv : ∀ i, i ≠ p → v i z ≤ value v i (O i))
    (best : ∀ B τ, Pose v O p t m {x,g} (O m) B τ → B p = {z} →
      ¬ (Rise v A B ∧ ∃ j, value v j (A j) < value v j (B j))) :
    ∀ j, Zone v O p t m j → value v j {x,g} ≤ value v j (A j) := by
  intro j hj
  apply le_of_not_gt
  intro claim
  let Y := Zone v O p t m
  have clear : Clear (OnSide Y (Arc v A)) := by
    intro U has
    obtain ⟨i,ui,no⟩ := pose.clear U has
    exact ⟨i,ui,fun j jU arc => no j jU ⟨arc.1.1,arc.2.1.1,arc.2.2⟩⟩
  obtain ⟨r,source,path⟩ := source_path clear j
  have hr := OnSide.backward path hj
  by_cases left : σ r = p
  · have away : Walk (Away v O t A) r j :=
      Relation.ReflTransGen.mono (fun _ _ e => ⟨e.1.1,e.2.1.1,e.2.2⟩) _ _ path
    obtain ⟨B,act⟩ := give pose.clear away hj.1 claim
    obtain ⟨τ,new⟩ := pose.shift_left left act
    have yC := (s.paid.active t (by simp)).2 yt
    have same := s.slide_private pose hm (by simp [insert_subset,yC,s.spare.mem]) hr.2.1 bare priv act
    exact best B τ new same ⟨act.better.rise,act.improved⟩
  have mr : σ r ≠ m := fun e => pose.frozen.out hr.1 (e.symm ▸ hm)
  obtain ⟨q,qc,eq⟩ := pose.aside_mem s.paid hr.1 left mr
  have src (i : I) (hi : Y i) : value v i (A r) ≤ value v i (A i) :=
    le_of_not_gt (fun e => source i ⟨hi,hr,e⟩)
  have xC := (s.paid.active t (by simp)).2 xt
  have hx : h ≠ x := fun e => (distinct s.paid).2.2 (s.paid.unique _ _ x xt (e ▸ s.at_m))
  have big : value v j {x,g} ≤ value v j {h,x} := by
    rw [pair_comm x g]
    exact major_pair s.trial.nn hx (s.highest.best j g s.spare.mem)
  exact s.g_no_bare_high pose pe ne yt hm hk bid bare zC priv
    (mem_insert_of_mem (mem_erase.mpr ⟨xy,xt⟩)) hr hj eq qc ((pose.aside left mr).symm.trans eq)
    src path (claim.trans_le big)

end TwoLow
#print axioms TwoLow.slide_private
#print axioms TwoLow.g_admitted_other_paid
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C P Q : Finset G}
variable {p t m : I} {rank : I → ℕ} {h u g z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

/-- At the p-vacancy, the omitted pool contains the original P
receipt, which already buys the retained ticket's actual heads.
A guarded pool would then complete the literal allocation. -/
theorem pool_not_guarded (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (pose : Pose v O p t m P (O m) A σ) (parts : Parts C P Q (O m))
    (pc : 2 ≤ P.card) (bare : A p = {z}) (big : v m h ≤ v m z)
    (kept : O p ⊆ Q) (oldPaid : Heads v p P (value v p (O p)))
    (pay : Early.Guarded v A P)
    (hist : Early.Guarded v O P ∨ ∃ V, Prior v C P h O t V) :
    ¬ Early.Guarded v A Q := by
  intro guard
  have floor : v p h ≤ value v p Q :=
    (s.paid.paid p h s.highest.label).trans (mono_value s.trial.nn _ kept)
  have pp := Heads.raise oldPaid (mono_value s.trial.nn _ kept)
  have low := (s.inside_setup hm).full_low pose parts pay guard ⟨p,floor,pp⟩ hist
  obtain ⟨V,test⟩ := s.plain_test hm bad pose parts (Subset.refl _) pc bare big pay guard low
  apply test.no (Equiv.refl I)
  intro j
  rw [Equiv.refl_apply]
  by_cases jp : j = p
  · subst j
    unfold Can
    rw [test.pool]
    exact ⟨floor,pp,self_heads s.trial.nn _ _⟩
  exact test.seats j jp

end TwoLow
#print axioms TwoLow.pool_not_guarded
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G}
variable {p t m k : I} {rank : I → ℕ} {h u g y c e z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem g_marked_parts (yt : y ∈ O t) :
    Parts C {y,g} (O p ∪ (O t).erase y) (O m) := by
  have pm := (distinct s.paid).2.1
  have tm := (distinct s.paid).2.2
  have pt := (distinct s.paid).1
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    rw [s.pad_parts.cover x,s.topPair]
    simp only [mem_insert,mem_union,mem_erase,mem_singleton]
    by_cases eq : x = y
    · subst x; simp [yt]
    tauto
  · intro x hx rest
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · rcases mem_union.mp rest with cp|erase
      · exact pt (s.paid.unique p t _ cp yt)
      exact (mem_erase.mp erase).1 rfl
    exact (mem_union.mp rest).elim (s.spare.free p) (fun e => s.spare.free t (mem_of_mem_erase e))
  · intro x hx hm
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact tm (s.paid.unique t m _ yt hm)
    exact s.spare.free m hm
  intro x hP hm
  rcases mem_union.mp hP with atP|atT
  · exact pm (s.paid.unique p m _ atP hm)
  exact tm (s.paid.unique t m _ (mem_of_mem_erase atT) hm)

theorem g_self_paid (pose : Pose v O p t m {y,g} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (yt : y ∈ O t) (hm : Home v O t m)
    (hk : Home v O t k) (bid : value v k (O k) < value v k {c,u})
    (bare : A p = {z}) (zC : z ∉ C) (priv : ∀ i, i ≠ p → v i z ≤ value v i (O i)) :
    Whole v A {y,g} := by
  have bad : ¬ HomeMixed v O p t u := fun h => (not_lt_of_ge (h k hk c (by rw [pe];simp))) bid
  have parts := s.g_marked_parts yt
  have yg : y ≠ g := fun he => s.spare.free t (he ▸ yt)
  let base := s.inside_setup hm
  have gp := base.guard_pair parts.swap.core_middle (card_pair yg) pose.rise
  have old := base.guard_pair parts.swap.core_middle (card_pair yg) (show Rise v O O from fun _ => le_rfl)
  have centres := s.g_sponsor_centres pose pe ne yt hm hk bid bare zC priv e (mem_insert_self _ _)
  have big : v m h ≤ v m z :=
    (atom_le s.trial.nn _ (show h ∈ ({h,e} : Finset G) by simp)).trans centres.2.le
  have notGuard := s.pool_not_guarded hm bad pose parts (card_pair yg).ge bare big
    (show O p ⊆ O p ∪ (O t).erase y from subset_union_left) (old p) gp (Or.inl old)
  rcases s.active_only hm bad pose parts (card_pair yg).ge gp (Or.inl old) with guard|move
  · exact (notGuard guard).elim
  obtain ⟨J,k,r,B,sub,jc,guard,off,want,src,act,slot⟩ := move
  have side : HomeGuard v O t {y,g} := fun i hi => s.shut_x yt i hi
  exact side.source pose.home src (pose.left slot)

end TwoLow
#print axioms TwoLow.g_marked_parts
#print axioms TwoLow.g_self_paid
end EFXNPlusFive.CommonTopMenu
