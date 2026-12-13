import EFXNPlusFive.CommonAtomic

/-! Repricing with two actual comparison maps [1455]. Only the
pre-creation one must pay J. If J is reached, the price charged
to the original holders no longer needs that term. -/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C J : Finset G} {O B F : I → Finset G}
  {h u g x y z : G} {p t m k i j w : I} {rank : I → ℕ}

def HasBare (v : I → G → ℝ) (O : I → Finset G) (p : I)
    (C : Finset G) (B : I → Finset G) (D : Finset G) : Prop :=
  ∃ i y, ¬ Home v O p i ∧ y ∈ D ∧ y ∉ C ∧ B i = {y}

namespace Frame
variable (s : Frame v C rank O p t m k h u g)
include s

theorem reprice (stock : Reserve C J F m j z x)
    (seats : ∀ i, i ≠ m → Can v h J F m i i)
    (cap : ∀ i, v i h ≤ value v i (B i)) (paid : Early.Guarded v B J)
    (owners : ∀ i, i = m ∨ ¬ Home v O p i → ¬ F i ⊆ C →
      HasBare v O p C O (F i) ∧ HasBare v O p C B (F i))
    (tag : ∀ i, ¬ Home v O p i → F i ⊆ C → i ≠ j → h ∈ F i) : False := by
  let Y (i : I) := i = m ∨ ¬ Home v O p i
  let Z (i : I) := ¬ Home v O p i
  obtain ⟨X,r⟩ := create (Can v h J F m) Y m (.inl rfl) seats (s.no_high stock)
  have uniq : ∀ i l y, y ∈ F i → y ∈ F l → i = l := by
    have base := (stock.stock J (Subset.refl J) stock.size.1).unique
    rwa [← stock.ticket,Function.update_eq_self] at base
  have region (i : I) (hi : i ∈ X) (ne : i ≠ m) : Z i := (r.region i hi).resolve_left ne
  have nc : ¬ F m ⊆ C := fun sub => stock.zc (sub (by simp [stock.start]))
  have apex (i : I) (hi : i ∈ X) (ic : F i ⊆ C) (ij : i ≠ j) : h ∈ F i :=
    tag _ (region i hi (fun e => nc (e ▸ ic))) ic ij
  have pre : Comparison v h C J F m Y X Z B :=
    ⟨s.trial.nn,r,uniq,fun i zi => .inr zi,region,
      fun i hi n => (owners i (r.region _ hi) n).2,fun i _ => cap i,.inl (fun i _ => paid i)⟩
  by_cases hit : j ∈ X
  · have old : Comparison v h C J F m Y X Z O :=
      ⟨s.trial.nn,r,uniq,fun i zi => .inr zi,region,
        fun i hi n => (owners i (r.region _ hi) n).1,fun i _ => s.setup.cap i,
        .inr ⟨j,hit,stock.ticket⟩⟩
    obtain ⟨i,y,zi,here,_,prior⟩ := old.stock m r.start nc
    have used := old.representative zi r.start here prior
    obtain ⟨a,ha,b,hb,ne,ac,bc⟩ := s.old_two old ⟨i,used⟩
    have hi : ∃ l ∈ X, h ∈ F l := by
      by_cases aj : a = j
      · exact ⟨b,hb,apex b hb bc (fun e => ne (aj.trans e.symm))⟩
      exact ⟨a,ha,apex a ha ac aj⟩
    obtain ⟨l,hl,expensive⟩ := hi
    exact (r.pull s.trial.nn (.inl rfl : Y m) hl (atom_le s.trial.nn m expensive)
      (.inr ⟨j,hit,stock.ticket⟩)).2 rfl
  obtain ⟨l,hl,lc⟩ := pre.contains_core
  exact s.atomic stock r hit ⟨l,hl,apex l hl lc (fun e => hit (e ▸ hl))⟩

end Frame
#print axioms Frame.reprice
end EFXNPlusFive.CommonHigh
