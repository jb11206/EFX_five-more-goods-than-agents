import EFXNPlusFive.CommonInnerThird

/-! The private-label two-centre split, abstracted to the exact
G-pair bank. A cheap old bare label is padded in place. Otherwise
the real path sells a high pair, and comparing the two genuine
centre prices decides which label is padded and which stays bare. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {A : I → Finset G} {C F P : Finset G}
variable {p m r j : I} {R : Finset I} {z q h y b : G} {τ : Equiv.Perm I}

namespace FourBank
variable (s : FourBank v (insert z C) (insert z F) P R A p m)
include s

omit [Fintype I] [Fintype G] in
theorem bare_price_return (no : ¬ ∃ C' P' B, PaidFour v C' P' B)
    (nn : ∀ i x, 0 ≤ v i x) (top : Highest v C h)
    (rn : Other p m r) (ra : r ∉ R) (bare : A r = {q}) (zC : z ∉ C) (qC : q ∉ C)
    (hF : h ∈ F) (yF : y ∈ F) (bF : b ∈ F) (yC : y ∈ C) (bC : b ∈ C)
    (hy : h ≠ y) (hb : h ≠ b) (yb : y ≠ b)
    (pPaid : value v p {h,y} ≤ v p z) (mPaid : value v m {h,y} ≤ v m z)
    (qPaid : ∀ i, Other p m i → v i q ≤ value v i (A i))
    (path : Route (Arc v A) r j τ) (pf : τ p = p) (mf : τ m = m)
    (buy : value v j (A j) < value v j {h,y}) : False := by
  classical
  have qz : q ≠ z := fun eq =>
    disjoint_left.mp (s.seat r rn) (show q ∈ A r by simp [bare]) (mem_insert.mpr (Or.inl eq))
  have qb : q ≠ b := fun e => qC (e.symm ▸ bC)
  have zb : z ≠ b := fun e => zC (e.symm ▸ bC)
  let H : Finset G := {h,y}
  have hFloor (i : I) : v i h ≤ value v i H := atom_le nn _ (by simp [H])
  have hQc : H ⊆ C := by simp [H,insert_subset,top.label,yC]
  have Q2 : ({q,b} : Finset G).card = 2 ∧ ({q,b} : Finset G) ⊆ insert q C :=
    ⟨card_pair qb,by simp [insert_subset,bC]⟩
  have Z2 : ({z,b} : Finset G).card = 2 ∧ ({z,b} : Finset G) ⊆ insert z C :=
    ⟨card_pair zb,by simp [insert_subset,bC]⟩
  have fh : H ⊆ insert q (insert z F) := by simp [H,insert_subset,hF,yF]
  have fq : ({q,b} : Finset G) ⊆ insert q (insert z F) := by simp [insert_subset,bF]
  have fz : ({z,b} : Finset G) ⊆ insert q (insert z F) := by simp [insert_subset,bF]
  have disQ : Disjoint H ({q,b} : Finset G) := by
    refine disjoint_left.mpr ?_
    intro x inH inQ
    simp only [H,mem_insert,mem_singleton] at inH inQ
    rcases inH with rfl|rfl <;> rcases inQ with eq|eq
    · exact qC (eq ▸ top.label)
    · exact hb eq
    · exact qC (eq ▸ yC)
    exact yb eq
  have disZ : Disjoint H ({z,b} : Finset G) := by
    refine disjoint_left.mpr ?_
    intro x inH inZ
    simp only [H,mem_insert,mem_singleton] at inH inZ
    rcases inH with rfl|rfl <;> rcases inZ with eq|eq
    · exact zC (eq ▸ top.label)
    · exact hb eq
    · exact zC (eq ▸ yC)
    exact yb eq
  have zH : z ∉ H := fun e => zC (hQc e)
  have qH : q ∉ H := fun e => qC (hQc e)
  have zQ : z ∉ ({q,b} : Finset G) := by simp [qz.symm,zb]
  have qZ : q ∉ ({z,b} : Finset G) := by simp [qz,qb]
  have fund (i : I) (a : G) (money : ℝ) (ph : v i h ≤ money) (pa : v i a ≤ money) :
      ∀ x ∈ insert a C, v i x ≤ money := by
    intro x hx
    rcases mem_insert.mp hx with rfl|cx
    · exact pa
    exact (top.best i x cx).trans ph
  have hOld (i : I) (io : Other p m i) : v i h ≤ value v i (A i) :=
    s.bank i io h (mem_insert_of_mem top.label)
  have zOld (i : I) (io : Other p m i) : v i z ≤ value v i (A i) :=
    s.bank i io z (mem_insert_self _ _)
  by_cases direct : v p q ≤ value v p H ∧ v m q ≤ v m z
  · have price (i : I) : value v i (A i) ≤ value v i (swapIn A r {q,b} i) := by
      by_cases ir : i = r
      · subst i; rw [bare,swapIn_self]; exact mono_value nn _ (by simp)
      rw [swapIn_off _ ir]
    obtain ⟨B,W,done⟩ := s.mount_private_third rn ra bare zC qC (Or.inl ⟨rfl,rfl⟩)
      Q2 ⟨card_pair hy,hQc.trans (subset_insert _ _)⟩ fq fh disQ.symm zQ zH (Equiv.refl I) rfl rfl
      (fun i io => fund i q _ ((hOld i io).trans (price i)) ((qPaid i io).trans (price i)))
      (fund p q _ (hFloor p) direct.1)
      (fund m q _ ((hFloor m).trans mPaid) direct.2)
    exact no ⟨_,W,B,done⟩
  have movement (i : I) : value v i (A i) ≤ value v i (swapIn A r H (τ i)) := by
    by_cases ik : i = j
    · subst i
      rw [path.endslot,swapIn_self]
      exact buy.le
    have ir : τ i ≠ r := fun e => ik (τ.injective (e.trans path.endslot.symm))
    rw [swapIn_off _ ir]
    rcases path.loose i ik with eq|want
    · rw [eq]
    exact want.le
  have afterQ (i : I) (io : Other p m i) :=
    fund i q _ ((hOld i io).trans (movement i)) ((qPaid i io).trans (movement i))
  have afterZ (i : I) (io : Other p m i) :=
    fund i z _ ((hOld i io).trans (movement i)) ((zOld i io).trans (movement i))
  by_cases ml : v m q ≤ v m z
  · have ph : value v p H ≤ v p q := (lt_of_not_ge (fun le => direct ⟨le,ml⟩)).le
    have pad : v p q ≤ value v p ({q,b} : Finset G) := atom_le nn _ (by simp)
    obtain ⟨B,W,done⟩ := s.mount_private_third rn ra bare zC qC (Or.inl ⟨rfl,rfl⟩)
      ⟨card_pair hy,hQc.trans (subset_insert _ _)⟩ Q2 fh fq disQ zH zQ τ pf mf afterQ
      (fund p q _ (((hFloor p).trans ph).trans pad) pad)
      (fund m q _ ((hFloor m).trans mPaid) ml)
    exact no ⟨_,W,B,done⟩
  · have mq : v m z ≤ v m q := (lt_of_not_ge ml).le
    by_cases pq : v p q ≤ v p z
    · have pad : v m q ≤ value v m ({q,b} : Finset G) := atom_le nn _ (by simp)
      obtain ⟨B,W,done⟩ := s.flip.mount_private_third rn.symm ra bare zC qC (Or.inl ⟨rfl,rfl⟩)
        ⟨card_pair hy,hQc.trans (subset_insert _ _)⟩ Q2 fh fq disQ zH zQ τ mf pf
        (fun i io => afterQ i io.symm)
        (fund m q _ ((((hFloor m).trans mPaid).trans mq).trans pad) pad)
        (fund p q _ ((hFloor p).trans pPaid) pq)
      exact no ⟨_,W,B,done⟩
    have pad : v m z ≤ value v m ({z,b} : Finset G) := atom_le nn _ (by simp)
    have pz : v p z ≤ v p q := (lt_of_not_ge pq).le
    obtain ⟨B,W,done⟩ := s.flip.mount_private_third rn.symm ra bare zC qC (Or.inr ⟨rfl,rfl⟩)
      ⟨card_pair hy,hQc.trans (subset_insert _ _)⟩ Z2 fh fz disZ qH qZ τ mf pf
      (fun i io => afterZ i io.symm)
      (fund m z _ (((hFloor m).trans mPaid).trans pad) pad)
      (fund p z _ (((hFloor p).trans pPaid).trans pz) pz)
    exact no ⟨_,W,B,done⟩

end FourBank
#print axioms FourBank.bare_price_return
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G}
variable {p t m k r j : I} {rank : I → ℕ} {h u g y c e z q f : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem g_no_bare_high (pose : Pose v O p t m {y,g} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (yt : y ∈ O t) (hm : Home v O t m)
    (hk : Home v O t k) (bid : value v k (O k) < value v k {c,u})
    (bare : A p = {z}) (zC : z ∉ C) (priv : ∀ j, j ≠ p → v j z ≤ value v j (O j))
    (hf : f ∈ insert e ((O t).erase y))
    (hr : Zone v O p t m r) (hj : Zone v O p t m j)
    (qbare : A r = {q}) (qC : q ∉ C)
    (origin : O (σ r) = {q})
    (src : ∀ i, Zone v O p t m i → value v i (A r) ≤ value v i (A i))
    (path : Walk (OnSide (Zone v O p t m) (Arc v A)) r j)
    (claim : value v j (A j) < value v j {h,f}) : False := by
  classical
  obtain ⟨B,R,bank,left,gain⟩ := s.g_bank pose pe ne yt hm hk bid bare zC priv
  let W := insert e ((O t).erase y)
  have eC : e ∈ C := (s.paid.active p (by simp)).2 (by rw [pe];simp)
  have wC : W ⊆ C := insert_subset eC ((erase_subset _ _).trans (s.paid.active t (by simp)).2)
  have he : h ≠ e := fun eq => (distinct s.paid).2.1
    (s.paid.unique _ _ e (by rw [pe];simp) (eq ▸ s.at_m))
  have ht : h ∉ O t := fun yes => (distinct s.paid).2.2 (s.paid.unique _ _ h yes s.at_m)
  have hn : h ∉ W := by
    intro yes
    exact (mem_insert.mp yes).elim he (fun e => ht (mem_of_mem_erase e))
  have ec : e ∉ (O t).erase y := fun yes => (distinct s.paid).1
    (s.paid.unique _ _ e (by rw [pe];simp) (mem_of_mem_erase yes))
  have three : W.card = 3 := by
    change (insert e ((O t).erase y)).card = 3
    rw [card_insert_of_notMem ec,card_erase_of_mem yt,s.triple]
  have size : (W.erase f).card = 2 := by rw [card_erase_of_mem hf,three]
  obtain ⟨b,hb⟩ := card_pos.mp (by rw [size]; decide : 0 < (W.erase f).card)
  have bw := mem_of_mem_erase hb
  have pz := s.g_sponsor_centres pose pe ne yt hm hk bid bare zC priv f hf
  let Y := Zone v O p t m
  have pathB : Walk (OnSide Y (Arc v B)) r j := by
    apply Relation.ReflTransGen.mono
      (show OnSide Y (Arc v A) ≤ OnSide Y (Arc v B) from ?_) _ _ path
    intro a b edge
    refine ⟨edge.1,edge.2.1,?_⟩
    change value v a (B a) < value v a (B b)
    rw [left a edge.1.1 edge.1.2.1,left b edge.2.1.1 edge.2.1.2.1]
    exact edge.2.2
  have clearB : Clear (OnSide Y (Arc v B)) := by
    intro U yes
    obtain ⟨j,hj,no⟩ := pose.clear U yes
    refine ⟨j,hj,?_⟩
    intro k hk edge
    apply no k hk
    have price := edge.2.2
    change value v k (B k) < value v k (B j) at price
    rw [left k edge.1.1 edge.1.2.1,left j edge.2.1.1 edge.2.1.2.1] at price
    exact ⟨edge.1.1,edge.2.1.1,price⟩
  obtain ⟨τ,route⟩ := route clearB pathB
  have pf : τ p = p := by
    by_contra moved
    exact (OnSide.forward (route.along _ moved).1 hr).2.1 rfl
  have mf : τ m = m := by
    by_contra moved
    exact (OnSide.forward (route.along _ moved).1 hr).2.2 rfl
  have qb : B r = {q} := (left r hr.1 hr.2.1).trans qbare
  have ra : r ∉ R := fun ir => by
    have num := (bank.pair r ir).1
    simp [qb] at num
  have qPaid (i : I) (io : Other p m i) : v i q ≤ value v i (B i) := by
    by_cases ih : Home v O t i
    · have no := pose.frozen.out hr.1
      have old : value v i (O (σ r)) ≤ value v i (O i) :=
        le_of_not_gt (fun ed => no (ih.tail ed))
      simpa only [origin,value,sum_singleton] using old.trans (gain i io)
    rw [left i ih io.1]
    simpa only [qbare,value,sum_singleton] using src i ⟨ih,io.1,io.2⟩
  have liftPath (a b : I) (path : Walk (OnSide Y (Arc v B)) a b) : Walk (Arc v B) a b :=
    Relation.ReflTransGen.mono (fun _ _ e => e.2.2) _ _ path
  have routeB : Route (Arc v B) r j τ :=
    ⟨route.endslot,fun i hi => (route.loose i hi).imp_right (fun e => e.2.2),
      fun i moved => ⟨liftPath _ _ (route.along i moved).1,liftPath _ _ (route.along i moved).2⟩⟩
  apply bank.bare_price_return s.trial.no4 s.trial.nn s.highest
    ⟨hr.2.1,hr.2.2⟩ ra qb zC qC
    (by simp) (mem_insert_of_mem hf) (mem_insert_of_mem bw) (wC hf) (wC bw)
    (fun e => hn (e.symm ▸ hf)) (fun e => hn (e.symm ▸ bw)) (mem_erase.mp hb).1.symm
    pz.1.le pz.2.le qPaid routeB pf mf
  rwa [left j hj.1 hj.2.1]

end TwoLow
#print axioms TwoLow.g_no_bare_high
end EFXNPlusFive.CommonTopMenu
