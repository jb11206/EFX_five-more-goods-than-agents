import EFXNPlusFive.CommonBWinner
import EFXNPlusFive.CommonAltExit
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d : G} {Y : Finset I}


theorem BBoard.rack (s : BBoard v C F A B p m Y z)
    (high : Highest v C h) (pay : Early.Guarded v A D) :
    Rack v (fun i => v i h) D p m (insert z F) B := by
  refine ⟨s.sep,s.all,fun i io _ hx => disjoint_left.mp (s.seat i io) hx,
    s.unique,?_,fun i io => ⟨s.bank _ io _ (mem_insert_of_mem high.label),
      fun x hx => (pay i x hx).trans (s.held i io)⟩⟩
  intro i io
  by_cases act : i ∈ Y
  · obtain ⟨f,d,_,eq⟩ := card_eq_two.mp (s.pair i act).1
    have core (x : G) (hx : x ∈ B i) : x ∈ C :=
      (mem_insert.mp ((s.pair i act).2 hx)).resolve_left
        (fun e => disjoint_left.mp (s.seat i io) hx (mem_insert.mpr (Or.inl e)))
    exact Or.inr (Or.inr ⟨f,d,eq,fun j => high.best j _ (core f (by simp [eq])),
      fun j => high.best j _ (core d (by simp [eq]))⟩)
  obtain ⟨f,_,eq⟩ := s.bare i io act
  exact Or.inr (Or.inl ⟨f,eq⟩)

namespace BWinner
variable (s : BWinner v C rank O p t m k h u g a b z y A σ)
include s

theorem seat : Zone v O p t m (σ.symm p) := by
  have outside : ¬Home v O t (σ.symm p) := by
    intro inside
    have eq := s.pose.frozen _ inside
    exact s.pout (((eq.symm.trans (σ.apply_symm_apply p))) ▸ inside)
  refine ⟨outside,?_,fun e => outside (e.symm ▸ s.hm)⟩
  intro eq
  have diff := s.pose.left (σ.apply_symm_apply p)
  rw [eq,s.zp] at diff
  have card := congrArg Finset.card diff
  rw [card_pair s.ay,card_singleton] at card
  contradiction

theorem clear : Clear (OnSide (Zone v O p t m) (Arc v A)) := by
  intro X has
  obtain ⟨i,ui,no⟩ := s.pose.clear X has
  exact ⟨i,ui,fun j jU arc => no j jU ⟨arc.1.1,arc.2.1.1,arc.2.2⟩⟩

theorem forbidden (xt : x ∈ O t) (hj : Zone v O p t m j)
    (claim : value v j (A j) < value v j (insert g ((O t).erase x))) :
    ¬ Walk (OnSide (Zone v O p t m) (Arc v A)) (σ.symm p) j := by
  intro path
  have away : Walk (Away v O t A) (σ.symm p) j :=
    Relation.ReflTransGen.mono (fun _ _ e => ⟨e.1.1,e.2.1.1,e.2.2⟩) _ _ path
  obtain ⟨B,act⟩ := give s.pose.clear away hj.1 claim
  obtain ⟨τ,new⟩ := s.pose.shift_left (σ.apply_symm_apply p) act
  have same := s.slide_private s.pose s.hm
    (by simp [insert_subset,s.ac,s.tc s.yt]) s.seat.2.1 s.zp s.priv act
  obtain ⟨W,ρ,legal,keep,rise,l,incr⟩ := s.alt_exit s.hm s.bad s.ab xt new same s.zc s.priv
    (fun i d hd => (s.current_guard xt i d hd).trans (act.better.rise i))
    (s.bank x xt) (s.guardAtP xt) s.mh (s.guardM xt)
  exact s.best x xt W ρ legal keep (act.better.rise.trans rise)
    ⟨l,(act.better.rise l).trans_lt incr⟩

theorem prepad (bank : BBoard v C (insert h (insert g ((O t).erase y))) A B p m Y z)
    (rn : Other p m r) (bare : B r = {q}) (qC : q ∉ C)
    (qPaid : ∀ i, Other p m i → v i q ≤ value v i (B i))
    (cheap : v m q ≤ v m z) : v p h ≤ v p q := by
  apply le_of_not_gt
  intro small
  have two : ((O t).erase y).card = 2 := by rw [card_erase_of_mem s.yt,s.triple]
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < ((O t).erase y).card by rw [two];decide)
  have dc := s.tc (mem_of_mem_erase hd)
  have qz : q ≠ z := fun e =>
    disjoint_left.mp (bank.seat r rn) (show q ∈ B r by simp [bare]) (mem_insert.mpr (Or.inl e))
  have qd : q ≠ d := fun e => qC (e.symm ▸ dc)
  have zd : z ≠ d := fun e => s.zc (e.symm ▸ dc)
  have ra : r ∉ Y := fun act => by
    have sz := (bank.pair r act).1
    simp [bare] at sz
  have free : Disjoint ({q,d} : Finset G) {h,g} := by
    have qh : q ≠ h := fun e => qC (e.symm ▸ s.highest.label)
    have qg : q ≠ g := fun e => qC (e.symm ▸ s.gc)
    have dh : d ≠ h := fun e => s.ht (e ▸ mem_of_mem_erase hd)
    have dg : d ≠ g := fun e => s.gt (e ▸ mem_of_mem_erase hd)
    simp [qh.symm,qg.symm,dh.symm,dg.symm]
  have price (i : I) : value v i (B i) ≤ value v i (swapIn B r {q,d} i) := by
    by_cases ir : i = r
    · subst i; rw [bare,swapIn_self]; exact mono_value s.trial.nn _ (by simp)
    rw [swapIn_off _ ir]
  have fund (i : I) (money : ℝ) (ph : v i h ≤ money) (pa : v i q ≤ money) :
      ∀ x ∈ insert q C, v i x ≤ money := by
    intro x hx
    rcases mem_insert.mp hx with rfl|cx
    · exact pa
    exact (s.highest.best i x cx).trans ph
  have big : v p h ≤ value v p {h,g} := atom_le s.trial.nn p (by simp)
  have core : ({h,g} : Finset G) ⊆ C := by simp [insert_subset,s.highest.label,s.gc]
  obtain ⟨W,R,done⟩ := bank.mount_private_third rn ra bare s.zc qC (Or.inl ⟨rfl,rfl⟩)
    ⟨card_pair qd,by simp [insert_subset,dc]⟩ ⟨card_pair s.hg,core.trans (subset_insert _ _)⟩
    (by simp [insert_subset,hd]) (by simp [insert_subset]) free (by simp [qz.symm,zd])
    (fun e => s.zc (core e)) (Equiv.refl I) rfl rfl
    (fun i io => fund i _ ((bank.bank i io _ (mem_insert_of_mem s.highest.label)).trans (price i))
      ((qPaid i io).trans (price i)))
    (fund p _ big (small.le.trans big)) (fund m _ s.mh cheap)
  exact s.trial.no4 ⟨_,R,W,done⟩

end BWinner
#print axioms BWinner.prepad
#print axioms BWinner.forbidden
end EFXNPlusFive.CommonTopMenu
