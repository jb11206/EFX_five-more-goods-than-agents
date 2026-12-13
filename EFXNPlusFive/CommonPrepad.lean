import EFXNPlusFive.CommonStock

/-!
# The exterior source test at creation

When an exterior singleton can supply Q, it is the literal receipt from
the pre-creation pose that must be paid. A home claimant can take Q if
it buys the missing singleton, h and every head of the remaining P.
-/
namespace EFXNPlusFive.CommonReach
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk Clear route)
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q M : Finset G} {O A B : I → Finset G}
  {h x z : G} {p d m s i k : I} {rank : I → ℕ} {σ : Equiv.Perm I}

/-- Possible slots, including the actual padded pure slot. -/
def Shapes (P Q M : Finset G) (z x : G) (F : I → Finset G) : Prop :=
  ∀ j, F j = P ∨ F j = Q ∨ F j = M ∨ F j = {z,x} ∨ ∃ y, F j = {y}

namespace Setup
variable (a : Setup v C rank O p d m h)
include a

theorem shape (pose : Pose v O p d m P (O m) A σ) (d' : I) (nd : d' ≠ d) :
    A d' = P ∨ A d' = O m ∨ ∃ y, A d' = {y} := by
  by_cases pp : σ d' = p
  · exact .inl (pose.left pp)
  by_cases mm : σ d' = m
  · exact .inr (.inl (pose.right a.state.paid mm))
  have dn : σ d' ≠ d := fun e => nd (σ.injective (e.trans pose.frozen.hole.symm))
  obtain ⟨y,_,ye⟩ := a.state.paid.bare (σ d') (by simp [pp,dn,mm])
  exact .inr (.inr ⟨y,(pose.aside pp mm).trans ye⟩)

theorem shapes (pose : Pose v O p d m P (O m) A σ) :
    Shapes P Q (O m) z x (padded A d s Q z x) := by
  intro j
  by_cases js : j = s
  · exact .inr (.inr (.inr (.inl (by rw [js,padded,Function.update_self]))))
  rw [padded,Function.update_of_ne js]
  by_cases jd : j = d
  · exact .inr (.inl (by rw [jd,Function.update_self]))
  rw [Function.update_of_ne jd]
  rcases a.shape pose j jd with e|e|e
  · exact .inl e
  · exact .inr (.inr (.inl e))
  exact .inr (.inr (.inr (.inr e)))

theorem ledger_block (l : Ledger (insert z C) B) (xc : x ∈ C) (sh : Shapes P Q (O m) z x B)
    (pay : ∀ i, v i h ≤ value v i (B i) ∧ v i z ≤ value v i (B i) ∧
      Heads v i P (value v i (B i)) ∧ Heads v i Q (value v i (B i))) : False := by
  apply l.finish a.state.no a.state.no4
  · intro i j
    obtain ⟨atom,pure,ph,qh⟩ := pay i
    change Heads v i (B j) (value v i (B i))
    rcases sh j with e|e|e|e|⟨y,e⟩
    · rw [e];exact ph
    · rw [e];exact qh
    · rw [e];exact fun g hg => (a.M_heads i g hg).trans atom
    · rw [e];exact pair_heads a.state.nn pure ((a.top.best i x xc).trans atom)
    rw [e];exact bare_heads ((a.state.nn i h).trans atom)
  intro i y hy
  rcases mem_insert.mp hy with rfl|yc
  · exact (pay i).2.1
  exact (a.top.best i y yc).trans (pay i).1

theorem source_pure (pose : Pose v O p d m P (O m) A σ)
    (src : OuterSource v O d A s) (sz : 2 ≤ P.card) (old : A s = {z}) :
    σ s ≠ p ∧ σ s ≠ m ∧ ∀ i, v i z ≤ value v i (A i) := by
  have np : σ s ≠ p := by
    intro e
    rw [← pose.left e,old,card_singleton] at sz
    omega
  have nm : σ s ≠ m := fun e => pose.frozen.out src.1 (e.symm ▸ a.inside)
  exact ⟨np,nm,fun i => by simpa [old,value] using pose.aside_whole src np nm i⟩

theorem prepad (pose : Pose v O p d m P (O m) A σ)
    (stock : Stock C P Q (O m) x) (src : OuterSource v O d A s)
    (zc : z ∉ C) (old : A s = {z}) (paidP : Early.Guarded v A P)
    (paidQ : Early.Guarded v A Q) (path : Home v O d k)
    (high : v k h ≤ value v k Q) (zp : v k z ≤ value v k Q)
    (extra : Heads v k P (value v k Q)) : False := by
  have sd : s ≠ d := fun e => src.1 (e.symm ▸ (.refl : Home v O d d))
  have whole := (a.source_pure pose src stock.patch.left.1 old).2.2
  obtain ⟨ρ,r⟩ := route (show Clear (Arrow v O) from a.state.clear) path
  let F := padded A d s Q z x
  have held (i : I) (hi : i ≠ d) : A i ⊆ F i := by
    by_cases si : i = s
    · simp [si,F,padded,old]
    simp [F,padded,hi,si]
  have take : F (ρ k) = Q := by simp [F,padded,r.endslot,sd.symm]
  apply a.ledger_block ((a.ledger pose stock sd zc old).permute ρ) stock.xc
    (P:=P) (Q:=Q) (fun i => a.shapes pose (ρ i))
  intro i
  change v i h ≤ value v i (F (ρ i)) ∧ v i z ≤ value v i (F (ρ i)) ∧
    Heads v i P (value v i (F (ρ i))) ∧ Heads v i Q (value v i (F (ρ i)))
  by_cases ik : i = k
  · rw [ik,take]
    exact ⟨high,zp,extra,self_heads a.state.nn _ _⟩
  have nd : ρ i ≠ d := fun e => ik (ρ.injective (e.trans r.endslot.symm))
  have gain : value v i (A i) ≤ value v i (F (ρ i)) := by
    apply le_trans _ (mono_value a.state.nn i (held _ nd))
    rcases r.loose i ik with fix|edge
    · rw [fix]
    have ne : ρ i ≠ i := by
      intro e
      simp [Arrow,e] at edge
    have hd : Home v O d i := (r.along i ne).1
    rw [pose.home i hd,pose.home (ρ i) (hd.tail edge)]
    exact le_of_lt edge
  exact ⟨((a.cap i).trans (pose.rise i)).trans gain,(whole i).trans gain,
    fun g hg => (paidP i g hg).trans gain,fun g hg => (paidQ i g hg).trans gain⟩

theorem prior (pose : Pose v O p d m P (O m) A σ)
    (stock : Stock C P Q (O m) x) (pc : P.card = 2) (guard : Early.Guarded v A Q) :
    Prior v C Q h O d A := by
  have cap (i : I) := (a.cap i).trans (pose.rise i)
  have small := a.pair_heads_at stock.patch.left.2 pc
  refine ⟨pose.clear,?_,fun i _ => cap i,fun i _ => guard i,?_⟩
  · intro i out z zc old
    have off : i ∉ ({p,d,m} : Finset I) :=
      fun yes => zc ((a.state.paid.active i yes).2 (by simp [old]))
    simp only [mem_insert,mem_singleton,not_or] at off
    refine ⟨σ.symm i,?_,?_⟩
    · intro hi
      have eq : i = σ.symm i := (σ.apply_symm_apply i).symm.trans (pose.frozen _ hi)
      exact out (eq.symm ▸ hi)
    rw [pose.aside (by simpa using off.1) (by simpa using off.2.2),
      σ.apply_symm_apply,old]
  intro s src z zc old k path high zp
  exact a.prepad pose stock src zc old (fun i g hg => (small i g hg).trans (cap i))
    guard path high zp (fun g hg => (small k g hg).trans high)

end Setup
#print axioms Setup.prepad
#print axioms Setup.prior
end EFXNPlusFive.CommonReach
