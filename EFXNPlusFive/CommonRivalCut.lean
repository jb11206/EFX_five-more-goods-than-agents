import EFXNPlusFive.CommonRivalSplit

/-! Two central rack exposures from one actual inside mixed request;
a bare exterior source must displace one of the two central prices. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}
variable {L pad : G} {V : I → Finset G}
namespace Deposit
variable (D : Deposit v C rank O p t m h u g c e k z w A σ)
include D

theorem two_racks (parts : O p = {a,b}) (td : Home v O t d)
    (claim : value v d (O d) < value v d {a,u}) :
    ∃ V W, Rack v (fun ℓ => v ℓ h) (Alt O t g z) p m {w,a,b,z} V ∧
      Rack v (fun ℓ => v ℓ h) (Alt O t g z) p m {b,w,h,z} W ∧
      (∀ ℓ, InX v O p t ℓ → V ℓ = A ℓ ∧ W ℓ = A ℓ) ∧
      (∀ ℓ, Other p m ℓ → value v ℓ (A ℓ) ≤ value v ℓ (V ℓ) ∧
        value v ℓ (A ℓ) ≤ value v ℓ (W ℓ)) := by
  have ap : a ∈ O p := by rw [parts];simp
  have dc : 2 ≤ (Alt O t g z).card := by rw [D.alt_three D.zt];decide
  have stage := D.toTwoLow.desk_stage D.inside D.pose (D.toTwoLow.alt_parts D.zt) dc D.bare
  have ext : insert w (insert z (O p) ∪ O m) = ({h,u,w,a,b,z} : Finset G) := by
    rw [parts,D.topPair]
    ext f
    simp only [mem_insert,mem_singleton,mem_union]
    tauto
  rw [ext] at stage
  let cone := D.toTwoLow.desk_cone D.inside D.pose dc
  have strict : desk v O A p d < value v d {a,u} := by rw [cone.oldPrice d td]; exact claim
  have high := strict.trans_le (major_pair D.trial.nn D.toTwoLow.hu
    (D.highest.best d a (D.pc ap)))
  obtain ⟨ψ,travel,fixed⟩ := cone.mixed_path stage td high
  have budget (ℓ : I) (ol : Other p m ℓ) :
      Pays v (fun ℓ => v ℓ h) (Alt O t g z) ℓ (desk v O A p ℓ) := by
    rw [desk,ite_eq_right ol.1]
    exact ⟨(D.setup.cap ℓ).trans (D.pose.rise ℓ),heads_of_ge D.trial.nn (D.paid_alt ℓ)⟩
  obtain ⟨res,new⟩ := two_mounts stage travel (D.toTwoLow.alternate_six D.zt parts D.wc) budget
    (fun ℓ => D.highest.best ℓ u D.uc) (fun ℓ => D.highest.best ℓ a (D.pc ap)) strict.le
  refine ⟨_,_,res.rack,new.rack,fun _ lx => ⟨unchanged lx fixed,unchanged lx fixed⟩,?_⟩
  intro ℓ ol
  simpa [desk,ol.1] using And.intro (res.gain ℓ ol) (new.gain ℓ ol)

theorem cut_price (_si : σ i = p) (rx : InX v O p t s) (_ri : s ≠ i)
    (bare : A s = {L}) (paidL : ∀ ℓ, ℓ ≠ p → v ℓ L ≤ value v ℓ (A ℓ)) :
    value v p (O p) < v p L ∨ v m w < v m L := by
  by_contra! neg
  obtain ⟨V,_,rack,_,fixed,gain⟩ := D.two_racks D.pp D.home D.offer
  have sm : s ≠ m := fun eq => rx.2 (eq.symm ▸ D.inside)
  have vbare := (fixed s rx).1.trans bare
  have zfree : z ∉ insert w (O p) := by
    intro hz
    rcases mem_insert.mp hz with eq|hp
    · exact D.wc (eq ▸ D.tc D.zt)
    exact D.distinct_pt hp D.zt rfl
  rw [show ({w,c,e,z} : Finset G) = insert z (insert w (O p)) by
    rw [D.pp];ext f;simp only [mem_insert,mem_singleton];tauto] at rack
  obtain ⟨V',new⟩ := Rack.pad D.trial.nn rack ⟨rx.1,sm⟩ vbare zfree
    (fun ℓ => D.highest.best ℓ z (D.tc D.zt))
    (fun ℓ ol => (paidL ℓ ol.1).trans (gain ℓ ol).1)
  have pp := D.setup.cap p
  have wp (ℓ) (hl : Other p m ℓ) : Heads v ℓ (O p) (value v ℓ (V' ℓ)) := by
    rw [D.pp]
    exact Heads.raise (D.at_high (D.pc D.cp) (D.pc D.ep) ℓ)
      ((le_max_left _ _).trans (new.paid ℓ hl).1)
  apply D.trial.no
  apply new.finish D.trial.nn (O p) {w}
  · intro f; simp only [mem_insert,mem_singleton];exact or_comm
  · intro f fp fw
    exact D.wc ((mem_singleton.mp fw) ▸ D.pc fp)
  · exact ⟨max_le pp neg.1,Heads.raise D.p_bound pp⟩
  · rw [value,sum_singleton]
    exact ⟨max_le D.mh neg.2,Heads.raise D.m_bound D.mh⟩
  · exact bare_heads ((D.trial.nn p h).trans pp)
  · rw [D.pp,show value v m {w} = v m w by simp [value]]
    exact Heads.raise (D.at_high (D.pc D.cp) (D.pc D.ep) m) D.mh
  exact fun ℓ hl => ⟨wp ℓ hl,bare_heads (sum_nonneg (fun f _ => D.trial.nn ℓ f))⟩

end Deposit

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g c e k a b z x y w q A B σ τ i j)
include R0


theorem cut : ∃ s L, SplitSource v C O A p t m i j s w L := by
  have dc : 2 ≤ (Alt O t g z).card := by rw [R0.alt_three R0.zt];decide
  have cone := R0.toTwoLow.desk_cone R0.inside R0.pose dc
  obtain ⟨s,src,path⟩ := source_path cone.clearX j
  have sx : InX v O p t s := by
    rcases Relation.ReflTransGen.cases_head path with e'|⟨_,edge,_⟩
    · exact e'.symm ▸ R0.xj
    exact edge.1
  have si : s ≠ i := fun eq => R0.separated' (eq ▸ path)
  have np : σ s ≠ p := fun eq => si (σ.injective (eq.trans R0.slot.symm))
  have nm : σ s ≠ m := fun eq => (R0.pose.frozen.out sx.2) (eq.symm ▸ R0.inside)
  obtain ⟨L,lc,bare⟩ := R0.pose.aside_mem R0.paid sx.2 np nm
  have paidL (ℓ : I) (lp : ℓ ≠ p) : v ℓ L ≤ value v ℓ (A ℓ) := by
    by_cases lm : ℓ = m
    · subst ℓ
      obtain ⟨n,xn,old⟩ := cone.origin s sx _ bare
      have le : value v m (O n) ≤ value v m (O m) := le_of_not_gt fun bid => xn.2 (R0.inside.tail bid)
      simpa [old,value] using le.trans (R0.pose.rise m)
    simpa [desk,lp] using cone.bare_price sx bare src ℓ ⟨lp,lm⟩
  exact ⟨s,L,sx,path,src,si,bare,lc,paidL,R0.cut_price R0.slot sx si bare paidL⟩

end Rivals
#print axioms Deposit.cut_price
#print axioms Rivals.cut
end
end EFXNPlusFive.CommonTopMenu
