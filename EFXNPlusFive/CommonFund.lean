import EFXNPlusFive.CommonDepositConflict

/-! The funded relation is defined directly by extending the actual
receipts. It is a preorder even for ties. A finite total preorder
would allow one real assignment paying every alternate head. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

def Fund (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g c e : G) (k : I) (z x : G) : Prop :=
  ∀ w A σ, Deposit v C rank O p t m h u g c e k z w A σ →
    ∃ y B τ, Deposit v C rank O p t m h u g c e k x y B τ ∧ Rise v A B

def Stocked (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g c e : G) (k : I) (z : G) : Prop :=
  ∃ w A σ, Deposit v C rank O p t m h u g c e k z w A σ

section
local notation "F" => Fund v C rank O p t m h u g c e k
local notation "S" => Stocked v C rank O p t m h u g c e k

theorem fund_refl (x : G) : F x x := fun w A σ D => ⟨w,A,σ,D,fun _ => le_rfl⟩

theorem Fund.trans (zx : F z x) (xy : F x y) : F z y := by
  intro w A σ D
  obtain ⟨w',A',σ',D',r⟩ := zx w A σ D
  obtain ⟨q,B,τ,E,s⟩ := xy w' A' σ' D'
  exact ⟨q,B,τ,E,r.trans s⟩

theorem fund_peak (J : Finset G) (ne : J.Nonempty)
    (cmp : ∀ x ∈ J, ∀ y ∈ J, F x y ∨ F y x) :
    ∃ x ∈ J, ∀ y ∈ J, F y x := by
  classical
  let mark (i) := J.filter (fun a => F a i)
  obtain ⟨x,hx,best⟩ := exists_max_image J (fun i => (mark i).card) ne
  refine ⟨x,hx,?_⟩
  intro y hy
  by_contra miss
  have xy := (cmp y hy x hx).resolve_left miss
  have sub : mark x ⊆ mark y := by
    intro a ha
    obtain ⟨ja,ax⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ja,ax.trans xy⟩
  have proper : mark x ⊂ mark y := by
    refine ⟨sub,fun e' => miss ?_⟩
    exact (mem_filter.mp (e' (mem_filter.mpr ⟨hy,fund_refl y⟩))).2
  exact (card_lt_card proper).not_ge (best y hy)

theorem fund_all (J : Finset G) (ne : J.Nonempty) (ok : ∀ x ∈ J, S x)
    (cmp : ∀ x ∈ J, ∀ y ∈ J, F x y ∨ F y x) :
    ∃ x ∈ J, ∃ w A σ, Deposit v C rank O p t m h u g c e k x w A σ ∧
      ∀ y ∈ J, Whole v A (Alt O t g y) := by
  classical
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    obtain ⟨x,hx,high⟩ := fund_peak J ne cmp
    by_cases some' : (J.erase x).Nonempty
    · obtain ⟨y,hy,w,A,σ,D,paid⟩ := ih (J.erase x) (erase_ssubset hx) some'
        (fun z hz => ok z (mem_of_mem_erase hz))
        (fun z hz u' hu => cmp z (mem_of_mem_erase hz) u' (mem_of_mem_erase hu))
      obtain ⟨q,B,τ,E,r⟩ := high y (mem_of_mem_erase hy) w A σ D
      refine ⟨x,hx,q,B,τ,E,?_⟩
      intro z hz
      by_cases eq : z = x
      · rw [eq];exact E.paid_alt
      exact (paid z (mem_erase.mpr ⟨eq,hz⟩)).up r
    obtain ⟨w,A,σ,D⟩ := ok x hx
    refine ⟨x,hx,w,A,σ,D,?_⟩
    intro z hz
    have eq : z = x := by by_contra nz;exact some' ⟨z,mem_erase.mpr ⟨nz,hz⟩⟩
    rw [eq];exact D.paid_alt

theorem Fork.separated (L : Fork v C rank O p t m h u g c e k) :
    ∃ z x, S z ∧ S x ∧ ¬ F z x ∧ ¬ F x z := by
  classical
  by_contra! miss
  let J := univ.filter (fun z => S z)
  obtain ⟨z,hz,i,ip,_,bid⟩ := L.claimant
  have mem (x) : x ∈ J ↔ S x := by simp [J]
  have ne : J.Nonempty := ⟨z,(mem z).mpr (L.deposit hz ip bid)⟩
  have cmp (x) (hx : x ∈ J) (y) (hy : y ∈ J) : F x y ∨ F y x :=
    or_iff_not_imp_left.mpr (miss x y ((mem x).mp hx) ((mem y).mp hy))
  obtain ⟨_,_,_,_,_,D,paid⟩ := fund_all J ne (fun x hx => (mem x).mp hx) cmp
  obtain ⟨y,hy,j,xj,buy⟩ := D.conflict
  have main := L.deposit hy xj.1 ((D.pose.rise _).trans_lt buy)
  exact (paid y ((mem _).mpr main) j).not_gt buy

end
#print axioms Fork.separated
end
end EFXNPlusFive.CommonTopMenu
