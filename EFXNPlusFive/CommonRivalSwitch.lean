import EFXNPlusFive.CommonRivals
import EFXNPlusFive.CommonAltStage

/-!
# A switch supported inside the actual current exterior cone [1236 §3]

A strict buyer on the old active cone gives an admissible remount.
Choose a Pareto-maximal such remount over the entire exterior X.
A changed slot outside that cone would have a strict predecessor among
such slots, a contradiction. This also identifies the image of the
new active cone, without imposing a shared order on the sponsors.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s d n : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

namespace Rivals

structure Switch (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
    (V : I → Finset G) (ρ : Equiv.Perm I) (l : I) : Prop where
  pose : Pose v O p t m {b,x,g} (O m) V ρ
  held : V p = {w}
  pin : ρ p = σ p
  slot : ρ l = p
  rise : Rise v A V
  stable : ∀ s, ¬ Walk (XArrow v O A p t) i s → V s = A s
  cone : ∀ s, Walk (XArrow v O V p t) l s → Walk (XArrow v O A p t) i s

variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem xclear : Clear (XArrow v O A p t) := by
  intro S hn
  obtain ⟨r,hr,src⟩ := R0.pose.clear S hn
  exact ⟨r,hr,fun d hd edge => src d hd ⟨edge.1.2,edge.2.1.2,edge.2.2⟩⟩

theorem move_cone (pick : Mount v A i (InX v O p t) (fun _ => True) J ρ)
    (mv : ρ d ≠ d) : Walk (XArrow v O A p t) i d := by
  classical
  by_contra off
  let L := univ.filter (fun r => ρ r ≠ r ∧ ¬ Walk (XArrow v O A p t) i r)
  have mem (r : I) : r ∈ L ↔ ρ r ≠ r ∧ ¬ Walk (XArrow v O A p t) i r := by simp [L]
  obtain ⟨r,hr,src⟩ := R0.xclear L ⟨d,(mem d).mpr ⟨mv,off⟩⟩
  obtain ⟨move,out⟩ := (mem r).mp hr
  let l := ρ.symm r
  have end' : ρ l = r := ρ.apply_symm_apply _
  have changed : ρ l ≠ l := fun he => move ((congrArg ρ (end'.symm.trans he)).trans end')
  have old : ρ l ≠ i := fun eq => out (by rw [←end',eq])
  have xL : InX v O p t l := by_contra fun no => changed (pick.fixed l no)
  have arc : XArrow v O A p t l r := by
    rw [← end']
    exact ⟨xL,pick.stays l xL,pick.strict l changed old⟩
  exact src l ((mem l).mpr ⟨changed,fun path => out (path.tail arc)⟩) arc

theorem switch (path : Walk (XArrow v O A p t) i r)
    (bid : value v r (A r) < value v r {b,x,g}) :
    ∃ V ρ l, R0.Switch V ρ l := by
  obtain ⟨π,run⟩ := route R0.xclear path
  let J := ({b,x,g} : Finset G)
  let X := InX v O p t
  have xr : X r := by
    rcases Relation.ReflTransGen.cases_tail path with eq|⟨_,_,step⟩
    · rw [eq];exact R0.xi
    exact step.2.1
  have ok : Mount v A i X (fun S => S = J) J π := by
    refine ⟨rfl,?_,?_⟩
    · intro d no
      exact (run.loose d (fun e' => no (e'.symm ▸ xr))).resolve_right (fun e' => no e'.1)
    intro d
    by_cases dr : d = r
    · right;rw [dr,seated_at run.endslot];exact bid
    have di : π d ≠ i := fun eq => dr (π.injective (eq.trans run.endslot.symm))
    rcases run.loose d dr with eq|step
    · exact .inl ⟨eq,fun h' => di (eq.trans h')⟩
    exact .inr (by rw [seated_off di];exact step.2.2)
  obtain ⟨D,δ,pick⟩ := choose_mount ⟨_,_,ok⟩
  have eq : D = J := pick.ok
  subst D
  have pure : Mount v A i X (fun _ => True) J δ :=
    ⟨trivial,pick.fixed,pick.change⟩
  let V := seated A i J δ
  let l := δ.symm i
  have slot : δ l = i := δ.apply_symm_apply _
  have fp : δ p = p := pick.fixed p (fun ep => ep.1 rfl)
  have keep : V p = {w} := by
    dsimp only [V];rw [seated_off (show δ p ≠ i by rw [fp];exact R0.xi.1.symm),fp,R0.bare]
  have stable (s : I) (off : ¬ Walk (XArrow v O A p t) i s) : V s = A s := by
    have same : δ s = s := by_contra fun mv => off (R0.move_cone pure mv)
    have diff : s ≠ i := fun eq => off (by rw [eq])
    dsimp only [V];rw [seated_off (show δ s ≠ i by rwa [same]),same]
  have clr : Settled v O t V := by
    intro S ne
    by_cases ep : p ∈ S
    · refine ⟨p,ep,fun d _ e' => ?_⟩
      have bad := e'.2.2
      rw [Arrow,keep,show value v d {w} = v d w by simp [value]] at bad
      exact ((R0.current d).trans (pick.gain d)).not_gt bad
    obtain ⟨d,hd,src⟩ := pick.clear S ne
    exact ⟨d,hd,fun l hl edge => src l hl ⟨⟨fun eq => ep (eq ▸ hl),edge.1⟩,
      ⟨fun eq => ep (eq ▸ hd),edge.2.1⟩,edge.2.2⟩⟩
  have better : Advance v A V := by
    intro d
    rcases pick.change d with ⟨same,ne⟩|gain
    · left;dsimp only [V];rw [seated_off (show δ d ≠ i by rwa [same]),same]
    exact .inr gain
  have frozen : Fixed v O t δ := fun d td => pick.fixed d (fun xd => xd.2 td)
  have pose : Pose v O p t m J (O m) V (δ.trans σ) := by
    refine ⟨?_,frozen.trans R0.pose.frozen,?_,R0.pose.more.trans better,clr⟩
    · funext d
      change seated A i J δ d = board O p t m J (O t) (O m) (σ (δ d))
      by_cases di : δ d = i
      · rw [seated_at di,di,R0.slot];simp [board]
      have np : σ (δ d) ≠ p := fun e' => di (σ.injective (e'.trans R0.slot.symm))
      rw [seated_off di,R0.pose.mounts,Function.comp_apply]
      simp only [board,ite_eq_right np]
    intro d td
    have di : d ≠ i := fun eq => R0.xi.2 (eq ▸ td)
    dsimp only [V];rw [seated_off (show δ d ≠ i by rwa [frozen d td]),frozen d td,R0.pose.home d td]
  refine ⟨V,δ.trans σ,l,pose,keep,congrArg σ fp,(congrArg σ slot).trans R0.slot,
    better.rise,stable,?_⟩
  intro d way
  induction way with
  | refl =>
    by_cases li : l = i
    · rw [li]
    exact R0.move_cone pure (show δ l ≠ l by rw [slot];exact Ne.symm li)
  | @tail l d _ edge ih =>
    by_contra off
    have val := edge.2.2
    rw [Arrow,stable d off] at val
    exact off (ih.tail ⟨edge.1,edge.2.1,(better.rise l).trans_lt val⟩)

theorem Switch.carry (turn : R0.Switch V ρ l)
    (way : Walk (XArrow v O A p t) d r)
    (out : ¬ Walk (XArrow v O A p t) i r) :
    Walk (XArrow v O V p t) d r := by
  induction way with
  | refl => exact .refl
  | @tail s r _ e' ih =>
    have off := fun path => out (Relation.ReflTransGen.tail path e')
    refine (ih off).tail ⟨e'.1,e'.2.1,?_⟩
    rw [Arrow,turn.stable _ out,turn.stable _ off]
    exact e'.2.2

#print axioms switch
#print axioms Switch.carry
end Rivals
end EFXNPlusFive.CommonTopMenu
