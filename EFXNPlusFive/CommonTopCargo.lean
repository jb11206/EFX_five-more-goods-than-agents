import EFXNPlusFive.CommonTopSweep

/-! Relabel the two free pads so that the purchased ticket contains
d. It is literally d+g+u, or b+g with d=b. Only the latter case has
a loose extra u. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {Q J : Finset G} {q y w c d l : G} {s : I}

def Cargo (u g b d : G) (J : Finset G) : Prop :=
  J = {d,g,u} ∨ (d = b ∧ J = {b,g})

def Free (u : G) (J R : Finset G) : Finset G :=
  if J.card = 2 then insert u R else R

namespace Cargo
variable (W : Cargo u g b d J)
include W

omit [Fintype I] [Fintype G] in
theorem has_g : g ∈ J := by
  rcases W with eq|⟨_,eq⟩ <;> rw [eq] <;> simp

omit [Fintype I] [Fintype G] in
theorem has_d : d ∈ J := by
  rcases W with eq|⟨e,eq⟩
  · rw [eq];simp
  rw [e,eq];simp

omit [Fintype I] [Fintype G] in
theorem inside (c : G) : J ⊆ ({c,d,g,u} : Finset G) := by
  rcases W with eq|⟨e,eq⟩
  · rw [eq];exact subset_insert _ _
  rw [e,eq]
  exact (show ({b,g} : Finset G) ⊆ {b,g,u} by simp).trans (subset_insert _ _)

theorem size (E : Compass v C rank O p t m h u g z a b)
    (hd : d ∈ insert b (O t)) : 2 ≤ J.card ∧ J.card ≤ 3 := by
  rcases W with eq|⟨_,eq⟩
  · rw [eq,card_insert_of_notMem (show d ∉ ({g,u} : Finset G)
      by simp [E.pad_g hd,E.pad_u hd]),card_pair E.ug.symm];decide
  rw [eq,card_pair E.bg];decide

theorem bill (E : Compass v C rank O p t m h u g z a b)
    (hd : d ∈ insert b (O t)) : Heads v t J (value v t {h,z}) := by
  have L := E.toTwoLow
  rcases W with eq|⟨_,eq⟩
  · rw [eq]
    have cap := E.highest.best t d (E.pad_core hd)
    have price := pair_price v t (L.not_top E.zt)
    have gu : value v t {g,u} ≤ value v t {h,z} := by
      rw [price,pair_price v t E.ug.symm]
      exact add_le_add (E.highest.best t g L.spare.mem) E.uz
    apply pad_heads E.trial.nn (card_pair E.ug.symm) gu
    intro y hy
    rw [pair_comm,price]
    rcases mem_insert.mp hy with e|e
    · rw [e,pair_price v t (E.pad_g hd)];exact add_le_add cap E.gz
    rw [mem_singleton.mp e,pair_price v t (E.pad_u hd)];exact add_le_add cap E.uz
  rw [eq]
  exact Heads.raise (L.at_high E.bc L.spare.mem t) (atom_le E.trial.nn t (by simp))

end Cargo

omit [Fintype I] [Fintype G] in
theorem Free.sub (u : G) (J R : Finset G) : R ⊆ Free u J R := by
  unfold Free
  split_ifs
  · exact subset_insert _ _
  exact Subset.rfl

namespace Compass
variable (E : Compass v C rank O p t m h u g z a b)
include E

theorem triple_free (hd : d ∈ insert b (O t)) (R : Finset G) :
    Free u {d,g,u} R = R := by
  simp [Free,card_insert_of_notMem (show d ∉ ({g,u} : Finset G)
    by simp [E.pad_g hd,E.pad_u hd]),card_pair E.ug.symm]

theorem pair_free (R : Finset G) : Free u {b,g} R = insert u R := by
  simp [Free,card_pair E.bg]

end Compass

namespace Sweep
variable (D : Sweep v O p t m h u g z a b x y c d A σ)
include D

theorem load (E : Compass v C rank O p t m h u g z a b)
    (W : Award v O p t m u g {c,d,g,u} J A B σ s) :
    Cargo u g b d J ∨ Cargo u g b c J := by
  have R := D.palette
  have paid (l : G) (hl : l ∈ insert b (O t)) (j : J = {l,g}) : l = b := by
    by_contra ne
    have lt' := (mem_insert.mp hl).resolve_left ne
    apply W.request
    rw [j]
    exact E.low_pair D.state.rise (by simp [lt']) (by simp)
  rcases W.shape with two|⟨three,hu⟩
  · obtain ⟨l,gl,eq⟩ := split_pair two W.locked
    have hl := W.inside (show l ∈ J by rw [eq];simp)
    rw [pair_comm] at eq
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with lc|ld|lg|lu
    · rw [lc] at eq
      have cb := paid c R.cm eq
      exact .inr (.inr ⟨cb,by rwa [← cb]⟩)
    · rw [ld] at eq
      have db := paid d R.dm eq
      exact .inl (.inr ⟨db,by rwa [← db]⟩)
    · exact (gl lg.symm).elim
    exfalso;apply W.request;rw [eq,lu]
    exact E.low_pair D.state.rise (by simp) (by simp)
  obtain ⟨l,hl,lg,lu,eq⟩ := third_label three W.locked hu E.ug.symm
  rw [insert_comm] at eq
  have loc := W.inside hl
  simp only [mem_insert,mem_singleton] at loc
  rcases loc with lc|ld|ng|nu
  · exact .inr (.inl (lc ▸ eq))
  · exact .inl (.inl (ld ▸ eq))
  · exact (lg ng).elim
  exact (lu nu).elim

theorem choose (E : Compass v C rank O p t m h u g z a b) :
    ∃ c' d' J B s, Sweep v O p t m h u g z a b x y c' d' A σ ∧
      Cargo u g b d' J ∧ Award v O p t m u g {c',d',g,u} J A B σ s := by
  obtain ⟨J,B,s,W⟩ := (D.round E).ticket E.toTwoLow E.msrc
  rcases D.load E W with ld|lc
  · exact ⟨c,d,J,B,s,D,ld,W⟩
  exact ⟨d,c,J,B,s,D.swap,lc,by rw [insert_comm];exact W⟩

end Sweep

omit [Fintype I] [Fintype G] in
theorem Parts.two_out (S : Parts C P (insert u (insert c J)) H)
    (fresh : u ∉ insert c J) (nc : c ∉ J) : Parts C P (insert u (insert c H)) J := by
  rw [insert_comm];exact (S.release fresh).flip.release nc

namespace Compass
variable (E : Compass v C rank O p t m h u g z a b)
include E

theorem unload (S : Parts C P {c,d,g,u} H)
    (hc : c ∈ insert b (O t)) (hd : d ∈ insert b (O t))
    (cd : c ≠ d) (W : Cargo u g b d J) :
    Parts C P (Free u J (insert c H)) J := by
  rcases W with eq|⟨db,eq⟩
  · rw [eq,E.triple_free hd]
    exact S.release (by simp [E.pad_u hc,E.pad_g hc,cd])
  rw [eq,E.pair_free]
  have rearr : ({c,d,g,u} : Finset G) = insert u (insert c {b,g}) := by
    rw [db];ext l;simp only [mem_insert,mem_singleton];tauto
  rw [rearr] at S
  exact S.two_out (by simp [(E.pad_u hc).symm,E.bu.symm,E.ug])
    (by simp [cd.trans_eq db,E.pad_g hc])

end Compass

#print axioms Sweep.choose
#print axioms Compass.unload

end
end EFXNPlusFive.CommonTopMenu
