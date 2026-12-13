import EFXNPlusFive.CommonLowSources
import EFXNPlusFive.CommonTopSuffix

/-! The actual selector-to-pad bridge. All residual statements use one
unchanged map O selected on the original fixed C. -/
namespace EFXNPlusFive
open Finset CommonTopMenu CommonTopRepair Quartet CommonJoint

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {P : Finset I} {O : I → Finset G}
variable {rank : I → ℕ} {h u g : G} {p t m : I}

theorem CommonJoint.Layout.twoLow (S : Layout v C rank O h u g p t m) :
    TwoLow v C rank O p t m h u g :=
  ⟨S.state,S.top,S.high,S.pair,S.triple,S.low_sources.1,S.low_sources.2.1,
    Early.mem_free.mpr S.spare.free⟩

theorem CommonTopMenu.TwoLow.layout (S : TwoLow v C rank O p t m h u g) :
    Layout v C rank O h u g p t m :=
  ⟨S.trial,S.highest,S.spare,S.topPair,S.hu,S.pair,S.triple⟩

namespace CommonTopMenu
/-- A disputed u-mixed pair, when it exists, certifies that M is not
a source and that the claimant is not reachable from m. -/
theorem TwoLow.mixed_buyer (S : TwoLow v C rank O p t m h u g)
    {i : I} {a : G} (ha : a ∈ O p) (bid : value v i (O i) < value v i {a,u}) :
    ¬ Source v O m ∧ ¬ Walk (Arrow v O) m i ∧
      (Walk (Arrow v O) p i ∨ Walk (Arrow v O) t i) := by
  have cap := S.highest.best i a ((S.paid.active p (by simp)).2 ha)
  have edge : Arrow v O i m := by
    unfold Arrow
    rw [S.topPair]
    exact bid.trans_le (major_pair S.trial.nn S.hu cap)
  have nm : ¬ Walk (Arrow v O) m i := fun path => no_loop S.trial.clear path edge
  exact ⟨fun src => not_lt_of_ge (src i) edge,nm,
    (S.origins i).imp_right (fun h' => h'.resolve_right nm)⟩

/-- The mixed-guarded residual contains a real unpayable alternate at
the same fixed optimum, including both terminal price certificates. -/
structure Alternate (v : I → G → ℝ) (O : I → Finset G)
    (p t m : I) (h u g z : G) (i : I) : Prop where
  mixed : ∀ k a, a ∈ O p → value v k {a,u} ≤ value v k (O k)
  pad : z ∈ O t
  guard : Early.Guarded v O (insert g ((O t).erase z))
  dispute : value v i (O i) < value v i (insert g ((O t).erase z))
  outside : ¬ Walk (Arrow v O) t i
  origin : Walk (Arrow v O) p i ∨ Walk (Arrow v O) m i
  higher : v i h < value v i ((O t).erase z)
  cheaper : v i z < v i g
  dearT : v t h < value v t ((O t).erase z)
  head : ∃ x ∈ insert u (O p), max (value v i (O t)) (value v i {h,g}) <
    value v i ((insert u (O p)).erase x)

theorem TwoLow.split (S : TwoLow v C rank O p t m h u g) :
    (¬ Source v O m ∧ ∃ a ∈ O p, ∃ i,
      value v i (O i) < value v i {a,u} ∧ ¬ Walk (Arrow v O) m i ∧
      (Walk (Arrow v O) p i ∨ Walk (Arrow v O) t i)) ∨
    ∃ z i, Alternate v O p t m h u g z i := by
  by_cases mixed : ∀ k a, a ∈ O p → value v k {a,u} ≤ value v k (O k)
  · obtain ⟨z,hz,i,guard,bid,out,origin,higher,cheaper⟩ := S.disputed mixed
    exact Or.inr ⟨z,i,mixed,hz,guard,bid,out,origin,higher,cheaper,
      S.any_t_price mixed hz bid,S.outside_price mixed out⟩
  push Not at mixed
  obtain ⟨i,a,ha,bid⟩ := mixed
  obtain ⟨nsource,nm,origin⟩ := S.mixed_buyer ha bid
  exact Or.inl ⟨nsource,a,ha,i,bid,nm,origin⟩

theorem mixed_split_or_exit (nn : ∀ i z, 0 ≤ v i z)
    (pos : ∀ i z, z ∈ C → 0 < v i z)
    (hex : Fintype.card G = Fintype.card I + 5) (top : Highest v C h)
    (start : PaidThree v C P O) (rank : I → ℕ) (inj : Function.Injective rank) :
    (∃ f : OwnerMap I G, IsEFX v f) ∨ (∃ C' P' B', PaidFour v C' P' B') ∨
    ∃ Q u g p t m, TwoLow v C rank Q p t m h u g ∧
      ((¬ Source v Q m ∧ ∃ a ∈ Q p, ∃ i,
        value v i (Q i) < value v i {a,u} ∧ ¬ Walk (Arrow v Q) m i ∧
        (Walk (Arrow v Q) p i ∨ Walk (Arrow v Q) t i)) ∨
       ∃ z i, Alternate v Q p t m h u g z i) := by
  rcases layout_or_exit nn pos hex top start rank inj with done|four|⟨Q,u,g,p,t,m,S⟩
  · exact Or.inl done
  · exact Or.inr (Or.inl four)
  exact Or.inr (Or.inr ⟨Q,u,g,p,t,m,S.twoLow,S.twoLow.split⟩)

#print axioms mixed_split_or_exit
end CommonTopMenu
end EFXNPlusFive

