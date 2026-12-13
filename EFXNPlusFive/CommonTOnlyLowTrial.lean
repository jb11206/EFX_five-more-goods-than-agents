import EFXNPlusFive.CommonTOnlyFour

/-! A proper head J of b+T and the high pair occupy disjoint slots.
The private label is padded with an actual omitted T atom. Depending
on the size of J this is either a full completion or four paid pairs. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C J T M : Finset G}
  {p t m i j r : I} {rank : I → ℕ} {h u g z a b f : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem exterior_low_trial (hm : Home v O t m) (off : ¬ Home v O t i)
    (rr : r ∉ ({p,t,m} : Finset I)) (zc : z ∉ C) (zr : O r = {z})
    (ri : Home v O r i) (first : Arc v O p r) (quiet : ∀ l, l ≠ p → v l z ≤ value v l (O l))
    (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (jz : TOnly v O p t m j) (iBid : value v i (O i) ≤ value v i {a,u})
    (jBid : value v j (O j) ≤ value v j T)
    (sub : J ⊆ insert b (O t)) (lo : 2 ≤ J.card) (hi : J.card ≤ 3)
    (fT : f ∈ O t) (fJ : f ∉ J) (fH : f ∉ ({h,g} : Finset G))
    (fj : (T = J ∧ M = {h,g}) ∨ (T = {h,g} ∧ M = J))
    (guard : Early.Guarded v O J)
    (mh : v m h ≤ value v m M) (mz : v m z ≤ value v m M)
    (mJ : Heads v m J (value v m M)) : False := by
  classical
  have S := s.exterior_parts ha hb ab
  have ac := (s.paid.active p (by simp)).2 ha
  have uc := (s.paid.active m (by simp)).2 s.at_u
  have fc := (s.paid.active t (by simp)).2 fT
  have fK : f ∉ ({a,u} : Finset G) := fun owns => S.pt f owns (mem_insert_of_mem fT)
  have au : a ≠ u := fun e => (distinct s.paid).2.1 (s.paid.unique _ _ a ha (e.symm ▸ s.at_u))
  have hg := s.hg
  have incoming : value v p (O p) ≤ v p z := by
    exact (show value v p (O p) < v p z by simpa [Arc,zr,value] using first).le
  have ksize : ({a,u} : Finset G).card = 2 := card_pair au
  have hsize : ({h,g} : Finset G).card = 2 := card_pair hg
  have base : Patch C {a,u} (insert b (O t)) {h,g} :=
    ⟨⟨ksize.ge,fun x hx => (S.cover x).2 (.inl hx)⟩,
      ⟨(show 2 ≤ (O t).card by rw [s.triple]; decide).trans (card_le_card (subset_insert ..)),fun x hx => (S.cover x).2 (.inr (.inl hx))⟩,
      ⟨hsize.ge,fun x hx => (S.cover x).2 (.inr (.inr hx))⟩,S.pt,S.ph,S.th⟩
  have rawPatch : Patch C {a,u} J {h,g} :=
    ⟨base.left,⟨lo,sub.trans base.middle.2⟩,base.right,
      fun x hx xj => base.pt x hx (sub xj),base.ph,fun x xj => base.th x (sub xj)⟩
  have sized : J.card = 2 ∨ J.card = 3 := by omega
  have bt : b ∉ O t := fun owns => (distinct s.paid).1 (s.paid.unique _ _ b hb owns)
  have coreBank (l : I) {w : ℝ} (zh : v l z ≤ w) (hh : v l h ≤ w) :
      ∀ x ∈ insert z C, v l x ≤ w := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact zh
    exact (s.highest.best _ _ hx).trans hh
  have fund (l : I) {w : ℝ} (zh : v l z ≤ w) (hh : v l h ≤ w) (jH : Heads v l J w) :
      FourHeads v {a,u} {z,f} T M l w := by
    have hp := s.fund_core_pair s.highest.label s.spare.mem hh
    refine ⟨pair_heads s.trial.nn zh ((s.highest.best l f fc).trans hh),?_,?_,
      s.fund_core_pair ac uc hh⟩
    · rcases fj with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact jH
      exact hp
    · rcases fj with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact hp
      exact jH
  have pz : v p z ≤ value v p ({z,f} : Finset G) := atom_le s.trial.nn p (mem_insert_self ..)
  have ph := ((s.paid.paid p h s.highest.label).trans incoming).trans pz
  have chars : f ∉ T ∧ f ∉ M := by
    rcases fj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨fJ,fH⟩
    exact ⟨fH,fJ⟩
  have patch : Patch C {a,u} T M := by
    rcases fj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact rawPatch
    exact rawPatch.flip
  rcases sized with pairs|triple
  · have sizes : ({a,u} : Finset G).card = 2 ∧ T.card = 2 ∧ M.card = 2 := by
      rcases fj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨ksize,pairs,hsize⟩
      exact ⟨ksize,hsize,pairs⟩
    exact s.exterior_private_four hm off rr zc zr ri jz iBid jBid patch sizes fc
      (fK) chars.1 chars.2 (coreBank p pz ph) (coreBank m mz mh)
      (fun l lp _ => coreBank l (quiet l lp) (s.paid.paid l h s.highest.label))
  have whole : insert f J = insert b (O t) := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_insert_of_mem fT) sub
    rw [card_insert_of_notMem fJ,triple,card_insert_of_notMem bt,s.triple]
  have docs : T.card + M.card = 5 := by
    rcases fj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [triple,hsize]
    rw [triple,hsize]
  apply s.exterior_private_trial (P:={z,f}) (M:=M) hm off rr zr ri jz iBid jBid
  · intro x hx
    rcases mem_insert.mp hx with rfl|xc
    · exact .inl (mem_insert_self ..)
    rcases (S.cover x).mp xc with xx|xx|xx
    · exact .inr (.inr (.inr xx))
    · rw [← whole] at xx
      rcases mem_insert.mp xx with rfl|xx
      · exact .inl (mem_insert_of_mem (mem_singleton_self _))
      rcases fj with ⟨rfl,_⟩|⟨_,rfl⟩
      · exact .inr (.inl xx)
      exact .inr (.inr (.inl xx))
    rcases fj with ⟨_,rfl⟩|⟨rfl,_⟩
    · exact .inr (.inr (.inl xx))
    exact .inr (.inl xx)
  · have size : ({z,f} : Finset G).card ≤ 2 := (card_insert_le z {f}).trans (by simp)
    omega
  · exact fund p pz ph (Heads.raise (guard p) (incoming.trans pz))
  · exact fund m mz mh mJ
  · exact fun l lp _ => fund l (quiet l lp) (s.paid.paid l h s.highest.label) (guard l)

end TwoLow
#print axioms TwoLow.exterior_low_trial
end EFXNPlusFive.CommonTopMenu
