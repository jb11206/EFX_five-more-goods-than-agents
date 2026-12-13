import EFXNPlusFive.CommonTOnlyDemand

/-! A minimal b+T head cannot have an m origin [1258] §2.
The three genuine paths return directly to the old joint selector;
no external pad, price order or positive-length path is needed. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P T M J K U : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d : I} {σ τ : Equiv.Perm I}


namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem exterior_head_no_m (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (off : ¬ Home v O t i) (bid : value v i (O i) < value v i {a,u})
    (jz : TOnly v O p t m j) (gBid : value v j (O j) < value v j {a,g})
    (sub : J ⊆ insert b (O t)) (size : 2 ≤ J.card)
    (guard : Early.Guarded v O J) (claim : value v k (O k) < value v k J) :
    ¬ Home v O m k := by
  intro mk
  obtain ⟨_,mi,fromP⟩ := L.mixed_buyer ha bid
  obtain ⟨σ,pi⟩ := route (show Clear (Arrow v O) from L.trial.clear) (fromP.resolve_right off)
  obtain ⟨τ,tj⟩ := route (show Clear (Arrow v O) from L.trial.clear) jz.1
  obtain ⟨ρ,mk'⟩ := route (show Clear (Arrow v O) from L.trial.clear) mk
  obtain ⟨pt,pm,tm⟩ := distinct L.paid
  have ac := (L.paid.active p (by simp)).2 ha
  have bc := (L.paid.active p (by simp)).2 hb
  have uc := (L.paid.active m (by simp)).2 L.at_u
  have au : a ≠ u := fun e => pm (L.paid.unique p m u (e ▸ ha) L.at_u)
  have ah : a ≠ h := fun e => pm (L.paid.unique p m h (e ▸ ha) L.at_m)
  have ag : a ≠ g := fun e => L.spare.free p (e ▸ ha)
  have ug : u ≠ g := fun e => L.spare.free m (e ▸ L.at_u)
  have at' : a ∉ O t := fun e => pt (L.paid.unique _ _ _ ha e)
  have ub : u ≠ b := fun e => pm (L.paid.unique p m b hb (e ▸ L.at_u))
  have hbb : h ≠ b := fun e => pm (L.paid.unique p m b hb (e ▸ L.at_m))
  have gb : g ≠ b := fun e => L.spare.free p (e.symm ▸ hb)
  have Jc : J ⊆ C := sub.trans (insert_subset bc (L.paid.active t (by simp)).2)
  have patch : Patch C {a,u} {h,g} J := by
    refine ⟨⟨(card_pair au).ge,insert_subset ac (singleton_subset_iff.mpr uc)⟩,
      ⟨(card_pair L.hg).ge,insert_subset L.highest.label (singleton_subset_iff.mpr L.spare.mem)⟩,
      ⟨size,Jc⟩,?_,?_,?_⟩
    · simp [ah,ag,L.hu.symm,ug]
    · intro d hd dj
      have hh := sub dj
      rcases mem_insert.mp hd with rfl|e
      · exact (mem_insert.mp hh).elim ab at'
      rw [mem_singleton.mp e] at hh
      exact (mem_insert.mp hh).elim ub L.off_u
    intro d hd dj
    have hh := sub dj
    rcases mem_insert.mp hd with rfl|e
    · exact (mem_insert.mp hh).elim hbb L.off_h
    rw [mem_singleton.mp e] at hh
    exact (mem_insert.mp hh).elim gb (L.spare.free t)
  exact three_counter L.trial.toSelected patch
    (fun d => ⟨L.pair_guarded ac uc d,L.pair_guarded L.highest.label L.spare.mem d,guard d⟩)
    pi tj mk' off mi jz.2.2 bid (gBid.le.trans (major_pair L.trial.nn L.hg
      (L.highest.best _ a ac))) claim.le

theorem exterior_t_only (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (off : ¬ Home v O t i) (bid : value v i (O i) < value v i {a,u})
    (jz : TOnly v O p t m j) (gBid : value v j (O j) < value v j {a,g})
    (sub : J ⊆ insert b (O t)) (size : 2 ≤ J.card)
    (guard : Early.Guarded v O J) (claim : value v k (O k) < value v k J) :
    TOnly v O p t m k := by
  have np := L.exterior_head_no_p ha hb ab jz gBid sub size guard claim
  have nm := L.exterior_head_no_m ha hb ab off bid jz gBid sub size guard claim
  exact ⟨((L.origins k).resolve_left np).resolve_right nm,np,nm⟩

theorem t_only_head (ha : a ∈ O p) (hb : b ∈ O p) (ab : a ≠ b)
    (off : ¬ Home v O t i) (bid : value v i (O i) < value v i {a,u})
    (jz : TOnly v O p t m j) (gBid : value v j (O j) < value v j {a,g}) :
    ∃ J ⊆ insert b (O t), b ∈ J ∧ 2 ≤ J.card ∧ J.card ≤ 3 ∧
      Early.Guarded v O J ∧ ∃ k, TOnly v O p t m k ∧ value v k (O k) < value v k J := by
  obtain ⟨J,sub,bj,size,small,guard,k,claim⟩ := L.exterior_minimum ha hb ab off bid
  exact ⟨J,sub,bj,size,small,guard,k,
    L.exterior_t_only ha hb ab off bid jz gBid sub size guard claim,claim⟩

end TwoLow

#print axioms TwoLow.t_only_head
end
end EFXNPlusFive.CommonTopMenu

