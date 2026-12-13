import EFXNPlusFive.CommonTopCompass

/-! A fixed b+g ticket can only be followed by a+z+u from
the h+x source, leaving a genuinely unpaid h+c demand. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B E' : I → Finset G} {Q J : Finset G} {q y w c d l : G} {s : I}

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem third_label (size : J.card = 3) (ha : a ∈ J) (hu : u ∈ J) (au : a ≠ u) :
    ∃ l, l ∈ J ∧ l ≠ a ∧ l ≠ u ∧ J = {a,l,u} := by
  have ua : u ∈ J.erase a := mem_erase.mpr ⟨au.symm,hu⟩
  obtain ⟨l,eq⟩ := card_eq_one.mp (show ((J.erase a).erase u).card = 1 by
    rw [card_erase_of_mem ua,card_erase_of_mem ha,size])
  obtain ⟨lu,la⟩ := mem_erase.mp (show l ∈ (J.erase a).erase u by rw [eq];simp)
  obtain ⟨na,hl⟩ := mem_erase.mp la
  exact ⟨l,hl,na,lu,by rw [pair_comm l u,← eq,insert_erase ua,insert_erase ha]⟩

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem Whole.pad (nn : ∀ i g, 0 ≤ v i g)
    (ab : a ≠ b) (abuy : Whole v A {a,b})
    (ay : Whole v A {a,y}) (by' : Whole v A {b,y}) :
    Early.Guarded v A (insert y {a,b}) := by
  intro i
  apply pad_heads nn (card_pair ab) (abuy i)
  intro z hz
  rcases mem_insert.mp hz with eq|eq
  · rw [eq];exact ay i
  rw [mem_singleton.mp eq];exact by' i

namespace FixedPair
variable (D : FixedPair v C O p t m h u g z a b x c A σ)
include D

theorem candidates (E : Compass v C rank O p t m h u g z a b)
    (W : Award v O p t m u a {a,z,c,u} J A B σ s) : J = {a,z,u} ∨ J = {a,c,u} := by
  rcases W.shape with two|⟨three,hu⟩
  · obtain ⟨l,al,eq⟩ := split_pair two W.locked
    have hl := W.inside (show l ∈ J by rw [eq];simp)
    simp only [mem_insert,mem_singleton] at hl
    exfalso;apply W.request;rw [eq]
    rcases hl with la|lz|lc|lu
    · exact (al la.symm).elim
    · rw [lz];exact E.cheaper E.ac (E.toTwoLow.not_top E.zt) D.hz
    · rw [lc];exact D.ac
    rw [lu];exact E.paid_u D.state.rise E.ac
  obtain ⟨l,hl,la,lu,eq⟩ := third_label three W.locked hu E.au
  have sub := W.inside hl
  simp only [mem_insert,mem_singleton] at sub
  rcases sub with h'|h'|h'|h'
  · exact (la h').elim
  · exact Or.inl (h' ▸ eq)
  · exact Or.inr (h' ▸ eq)
  exact (lu h').elim

theorem no_bg (E : Compass v C rank O p t m h u g z a b)
    (W : Award v O p t m u a {a,z,c,u} {a,l,u} A B σ s)
    (sp : σ s = p) (dt : d ∈ O t) (lt' : l ∈ O t)
    (fresh : d ∉ ({a,l,u} : Finset G)) (pair : Whole v A {b,d})
    (cost : v t h ≤ v t l + v t d)
    (pool : (insert d {a,l,u} : Finset G) = {a,z,c,u}) : False := by
  have L := E.toTwoLow
  have old := D.bg_home.source D.state.home W.src (D.state.left sp)
  have head := Whole.pad E.trial.nn E.bg old pair
    (E.low_pair D.state.rise (by simp : g ∈ insert u (insert g (O t))) (by simp [dt]))
  have S : Parts C {b,g} (insert d {a,l,u}) {h,x} := by rw [pool];exact D.physical
  apply L.pad_menu D.state S fresh (card_pair (L.not_top D.xt)) sp W.step head W.guard
  have bcap : v t b + v t d ≤ value v t (insert d {b,g}) := by
    rw [← pair_price v t (E.pt_ne E.bp dt)]
    exact mono_value E.trial.nn _ (insert_subset (by simp) (singleton_subset_iff.mpr (by simp)))
  have acap : v t a + v t l ≤ value v t {a,l,u} := by
    rw [← pair_price v t (E.pt_ne E.ap lt')]
    exact mono_value E.trial.nn _ (insert_subset (by simp) (singleton_subset_iff.mpr (by simp)))
  have high := E.high
  rw [E.pp,pair_price v t E.ab] at high
  apply le_of_not_gt
  intro small
  obtain ⟨hb,ha⟩ := max_lt_iff.mp small
  have less := add_lt_add (acap.trans_lt ha) (bcap.trans_lt hb)
  rw [add_add_add_comm] at less
  exact (add_le_add high cost).not_gt less

theorem no_marked (E : Compass v C rank O p t m h u g z a b)
    (W : Award v O p t m u a {a,z,c,u} {a,l,u} A B σ s)
    (sm : σ s = m) (dt : d ∈ O t)
    (fresh : d ∉ ({a,l,u} : Finset G)) (guard : Whole v A {h,d})
    (pool : (insert d {a,l,u} : Finset G) = {a,z,c,u}) : False := by
  have L := E.toTwoLow
  have old := D.hx_home.source D.state.home W.src (D.state.right L.paid sm)
  have head := Whole.pad E.trial.nn (L.not_top D.xt) old guard
    (E.low_pair D.state.rise (by simp [D.xt] : x ∈ insert u (insert g (O t))) (by simp [dt]))
  have S : Parts C {h,x} (insert d {a,l,u}) {b,g} := by rw [pool];exact D.physical.reverse
  apply L.pad_menu (L.swap_pose E.msrc D.state) S fresh (card_pair E.bg)
    (by simp [sm] : (σ.trans (Equiv.swap p m)) s = p) W.step head W.guard
  exact (atom_le E.trial.nn t (show h ∈ (insert d {h,x} : Finset G) by simp)).trans
    (le_max_left _ _)

theorem offer (E : Compass v C rank O p t m h u g z a b) :
    ∃ B s, Award v O p t m u a {a,z,c,u} {a,z,u} A B σ s ∧ σ s = m ∧
      ¬ Whole v A {h,c} := by
  obtain ⟨J,B,s,W⟩ := (D.round E).ticket E.toTwoLow E.msrc
  rcases D.candidates E W with eq|eq
  · subst J
    have fresh : c ∉ ({a,z,u} : Finset G) :=
      by simp [(E.pt_ne E.ap D.ct).symm,(D.zc E).symm,E.tu D.ct]
    have pool : (insert c {a,z,u} : Finset G) = {a,z,c,u} := by
      ext l;simp only [mem_insert,mem_singleton];tauto
    rcases W.which with sp|sm
    · exact (D.no_bg E W sp D.ct E.zt fresh D.bc (D.cover E) pool).elim
    exact ⟨B,s,W,sm,fun guard => D.no_marked E W sm D.ct fresh guard pool⟩
  subst J
  have fresh : z ∉ ({a,c,u} : Finset G) :=
    by simp [(E.pt_ne E.ap E.zt).symm,D.zc E,E.tu E.zt]
  have pool : (insert z {a,c,u} : Finset G) = {a,z,c,u} := by
    ext l;simp only [mem_insert,mem_singleton];tauto
  rcases W.which with sp|sm
  · exact (D.no_bg E W sp E.zt D.ct fresh
      (E.cheaper E.bc (E.toTwoLow.not_top E.zt) D.hz) (by rw [add_comm];exact D.cover E)
      pool).elim
  exact (D.no_marked E W sm E.zt fresh D.hz pool).elim

end FixedPair

namespace Compass
variable (E : Compass v C rank O p t m h u g z a b)
include E

theorem hz_bill : Heads v t {a,z,u} (value v t {h,z}) := by
  have hz := E.toTwoLow.not_top E.zt
  have az := E.pt_ne E.ap E.zt
  have au := E.au
  have zu := E.tu E.zt
  have price := pair_price v t hz
  have za : value v t {z,u} ≤ value v t {h,z} := by
    rw [pair_price v t zu,price]
    exact add_le_add (E.highest.best t z (E.tc E.zt)) E.uz
  apply pad_heads E.trial.nn (card_pair zu) za
  intro y hy
  rw [pair_comm]
  rcases mem_insert.mp hy with eq|eq
  · rw [eq,pair_price v t az,price]
    exact add_le_add (E.highest.best t a E.ac) le_rfl
  rw [mem_singleton.mp eq,pair_price v t au,price]
  exact add_le_add (E.highest.best t a E.ac) E.uz

end Compass

#print axioms FixedPair.offer
#print axioms Compass.hz_bill

end
end EFXNPlusFive.CommonTopMenu
