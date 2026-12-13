import EFXNPlusFive.CommonInnerGDeck

/-! Add one actual pair at a previously bare position, plus one
central pair and a central bare. The assigned slot set is explicit.
A physical bare label may move into or out of the enlarged core. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {A : I → Finset G} {C F P U T K : Finset G}
variable {p m r : I} {R : Finset I} {w : G}

theorem FourBank.mount_third (s : FourBank v C F P R A p m)
    (rn : Other p m r) (ra : r ∉ R)
    (pairOld : ∀ i ∈ R, A i ⊆ U)
    (bareOld : ∀ i, Other p m i → i ≠ r → i ∉ R → ∃ z, z ∉ U ∧ A i = {z})
    (tShape : T.card = 2 ∧ T ⊆ U) (kShape : K.card = 2 ∧ K ⊆ U)
    (wU : w ∉ U) (tk : Disjoint T K) (wt : w ∉ T) (wk : w ∉ K)
    (unclaimed : ∀ i, Other p m i → i ≠ r → Disjoint (A i) (T ∪ K ∪ {w}))
    (covers : ∀ x ∉ U, x = w ∨ ∃ i, Other p m i ∧ i ≠ r ∧ x ∈ A i)
    (τ : Equiv.Perm I) (fixp : τ p = p) (fixm : τ m = m)
    (pay : ∀ i, Other p m i → ∀ x ∈ U, v i x ≤ value v i
       (swapIn A r T (τ i)))
    (payP : ∀ x ∈ U, v p x ≤ value v p K)
    (payM : ∀ x ∈ U, v m x ≤ v m w) :
    ∃ B W, PaidFour v U W B := by
  classical
  let A' := swapIn A r T ∘ τ
  let B := swapIn (swapIn A' p K) m {w}
  let J := (insert r R).map τ.symm.toEmbedding
  have jp : p ∉ J := by
    intro yes
    obtain ⟨i,hi,eq⟩ := mem_map.mp yes
    have same : i = p := (τ.eq_symm_apply.mp eq.symm).symm.trans fixp
    rcases mem_insert.mp hi with e|inside
    · exact rn.1 (e.symm.trans same)
    exact s.outsideP (same ▸ inside)
  have jm : m ∉ J := by
    intro yes
    obtain ⟨i,hi,eq⟩ := mem_map.mp yes
    have same : i = m := (τ.eq_symm_apply.mp eq.symm).symm.trans fixm
    rcases mem_insert.mp hi with e|inside
    · exact rn.2 (e.symm.trans same)
    exact s.outsideM (same ▸ inside)
  have atP : B p = K := (swapIn_off _ s.sep).trans (swapIn_self _ _ _)
  have atM : B m = {w} := swapIn_self _ _ _
  have atR (i : I) (io : Other p m i) : B i = swapIn A r T (τ i) :=
    (swapIn_off _ io.2).trans (swapIn_off _ io.1)
  have memJ (i : I) : i ∈ J ↔ τ i ∈ insert r R := by
    constructor
    · intro hi
      obtain ⟨j,hj,e⟩ := mem_map.mp hi
      have eq : τ i = j := τ.eq_symm_apply.mp e.symm
      rwa [eq]
    intro hi
    exact mem_map.mpr ⟨τ i,hi,by simp⟩
  have τOther (i : I) (io : Other p m i) : Other p m (τ i) :=
    ⟨fun e => io.1 (τ.injective (e.trans fixp.symm)),
      fun e => io.2 (τ.injective (e.trans fixm.symm))⟩
  refine ⟨B,insert p J,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rw [card_insert_of_notMem jp,card_map,card_insert_of_notMem ra,s.count]
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · rwa [atP]
    have io : Other p m i := ⟨fun eq => jp (eq ▸ hi),fun eq => jm (eq ▸ hi)⟩
    rw [atR i io]
    rcases mem_insert.mp ((memJ i).mp hi) with e|hr
    · rwa [e,swapIn_self]
    have no : τ i ≠ r := fun e => ra (e ▸ hr)
    rw [swapIn_off _ no]
    exact ⟨(s.pair _ hr).1,pairOld _ hr⟩
  · intro i ni
    have ip : i ≠ p := fun e => ni (e.symm ▸ mem_insert_self _ _)
    by_cases im : i = m
    · subst i
      exact ⟨w,wU,atM⟩
    have no : τ i ∉ insert r R := fun e => ni (mem_insert_of_mem ((memJ i).mpr e))
    simp only [mem_insert,not_or] at no
    rw [atR i ⟨ip,im⟩,swapIn_off _ no.1]
    exact bareOld _ (τOther i ⟨ip,im⟩) no.1 no.2
  · intro x xU
    rcases covers x xU with rfl|⟨i,io,ir,ix⟩
    · exact ⟨m,by simp [atM]⟩
    have actual : Other p m (τ.symm i) := by
      have pEq : τ.symm p = p := (τ.eq_symm_apply.mpr fixp).symm
      have mEq : τ.symm m = m := (τ.eq_symm_apply.mpr fixm).symm
      exact ⟨fun eq => io.1 (τ.symm.injective (eq.trans pEq.symm)),
        fun eq => io.2 (τ.symm.injective (eq.trans mEq.symm))⟩
    exact ⟨τ.symm i,by rwa [atR _ actual,Equiv.apply_symm_apply,swapIn_off _ ir]⟩
  · intro i j x xi xj
    by_cases ip : i = p <;> by_cases jp : j = p
    · exact ip.trans jp.symm
    · subst i
      rw [atP] at xi
      by_cases jm : j = m
      · subst j
        rw [atM,mem_singleton] at xj
        exact (wk (xj ▸ xi)).elim
      rw [atR j ⟨jp,jm⟩] at xj
      by_cases jr : τ j = r
      · rw [jr,swapIn_self] at xj
        exact (disjoint_left.mp tk xj xi).elim
      rw [swapIn_off _ jr] at xj
      exact (disjoint_left.mp (unclaimed _ (τOther j ⟨jp,jm⟩) jr)
        xj (mem_union_left _ (mem_union_right _ xi))).elim
    · subst j
      rw [atP] at xj
      by_cases im : i = m
      · subst i
        rw [atM,mem_singleton] at xi
        exact (wk (xi ▸ xj)).elim
      rw [atR i ⟨ip,im⟩] at xi
      by_cases ir : τ i = r
      · rw [ir,swapIn_self] at xi
        exact (disjoint_left.mp tk xi xj).elim
      rw [swapIn_off _ ir] at xi
      exact (disjoint_left.mp (unclaimed _ (τOther i ⟨ip,im⟩) ir)
        xi (mem_union_left _ (mem_union_right _ xj))).elim
    by_cases im : i = m <;> by_cases jm : j = m
    · exact im.trans jm.symm
    · subst i
      rw [atM,mem_singleton] at xi
      subst x
      rw [atR j ⟨jp,jm⟩] at xj
      by_cases jr : τ j = r
      · rw [jr,swapIn_self] at xj
        exact (wt xj).elim
      rw [swapIn_off _ jr] at xj
      exact (disjoint_left.mp (unclaimed _ (τOther j ⟨jp,jm⟩) jr) xj (by simp)).elim
    · subst j
      rw [atM,mem_singleton] at xj
      subst x
      rw [atR i ⟨ip,im⟩] at xi
      by_cases ir : τ i = r
      · rw [ir,swapIn_self] at xi
        exact (wt xi).elim
      rw [swapIn_off _ ir] at xi
      exact (disjoint_left.mp (unclaimed _ (τOther i ⟨ip,im⟩) ir) xi (by simp)).elim
    rw [atR i ⟨ip,im⟩] at xi
    rw [atR j ⟨jp,jm⟩] at xj
    by_cases ir : τ i = r <;> by_cases jr : τ j = r
    · exact τ.injective (ir.trans jr.symm)
    · rw [ir,swapIn_self] at xi
      rw [swapIn_off _ jr] at xj
      exact (disjoint_left.mp (unclaimed _ (τOther j ⟨jp,jm⟩) jr)
        xj (mem_union_left _ (mem_union_left _ xi))).elim
    · rw [jr,swapIn_self] at xj
      rw [swapIn_off _ ir] at xi
      exact (disjoint_left.mp (unclaimed _ (τOther i ⟨ip,im⟩) ir)
        xi (mem_union_left _ (mem_union_left _ xj))).elim
    rw [swapIn_off _ ir] at xi
    rw [swapIn_off _ jr] at xj
    exact τ.injective (s.unique _ _ (τOther i ⟨ip,im⟩) (τOther j ⟨jp,jm⟩) x xi xj)
  intro i x hx
  by_cases ip : i = p
  · subst i; rw [atP]; exact payP x hx
  by_cases im : i = m
  · subst i
    rw [atM]
    simpa only [value,sum_singleton] using payM x hx
  rw [atR i ⟨ip,im⟩]
  exact pay i ⟨ip,im⟩ x hx

#print axioms FourBank.mount_third
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {A : I → Finset G} {C F P T K : Finset G}
variable {p m r : I} {R : Finset I} {z q w a : G}

namespace FourBank
variable (s : FourBank v (insert z C) (insert z F) P R A p m)
include s

theorem mount_private_third (rn : Other p m r) (ra : r ∉ R)
    (bare : A r = {q}) (zC : z ∉ C) (qC : q ∉ C)
    (choice : (w = z ∧ a = q) ∨ (w = q ∧ a = z))
    (tShape : T.card = 2 ∧ T ⊆ insert a C)
    (kShape : K.card = 2 ∧ K ⊆ insert a C)
    (tf : T ⊆ insert q (insert z F)) (kf : K ⊆ insert q (insert z F))
    (tk : Disjoint T K) (wt : w ∉ T) (wk : w ∉ K)
    (τ : Equiv.Perm I) (fixp : τ p = p) (fixm : τ m = m)
    (pay : ∀ i, Other p m i → ∀ x ∈ insert a C, v i x ≤ value v i (swapIn A r T (τ i)))
    (payP : ∀ x ∈ insert a C, v p x ≤ value v p K)
    (payM : ∀ x ∈ insert a C, v m x ≤ v m w) :
    ∃ B W, PaidFour v (insert a C) W B := by
  classical
  have qr : q ∈ A r := by simp [bare]
  have qz : q ≠ z := fun eq =>
    disjoint_left.mp (s.seat r rn) qr (mem_insert.mpr (Or.inl eq))
  have wC : w ∉ insert a C := by rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [qz,qz.symm,qC,zC]
  have old_core (i : I) (ir : i ∈ R) : A i ⊆ C := by
    have io : Other p m i := ⟨fun e => s.outsideP (e ▸ ir),fun e => s.outsideM (e ▸ ir)⟩
    intro x hx
    rcases mem_insert.mp ((s.pair i ir).2 hx) with rfl|h
    · exact (disjoint_left.mp (s.seat i io) hx (mem_insert_self _ _)).elim
    exact h
  have apart (i : I) (io : Other p m i) (ir : i ≠ r) :
      Disjoint (A i) (insert q (insert z F)) := by
    refine disjoint_left.mpr ?_
    intro x hx h
    rcases mem_insert.mp h with e|h
    · exact ir (s.unique i r io rn q (e ▸ hx) qr)
    exact disjoint_left.mp (s.seat i io) hx h
  apply s.mount_third rn ra
    (fun i hi => (old_core i hi).trans (subset_insert _ _)) ?_
    tShape kShape wC tk wt wk ?_ ?_ τ fixp fixm pay payP payM
  · intro i io ir j
    obtain ⟨v',vc,bare'⟩ := s.bare i io j
    have xq : v' ≠ q := fun eq => disjoint_left.mp (apart i io ir)
      (show v' ∈ A i by simp [bare']) (mem_insert.mpr (Or.inl eq))
    refine ⟨v',?_,bare'⟩
    intro x
    rcases mem_insert.mp x with xa|xC
    · rcases choice with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact xq xa
      exact vc (mem_insert.mpr (Or.inl xa))
    exact vc (mem_insert_of_mem xC)
  · intro i io ir
    apply disjoint_left.mpr
    intro x hl hr
    have all : x ∈ insert q (insert z F) := by
      simp only [mem_union,mem_singleton] at hr
      rcases hr with (h|h)|rfl
      · exact tf h
      · exact kf h
      rcases choice with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
    exact disjoint_left.mp (apart i io ir) hl all
  · intro x xc
    by_cases xw : x = w
    · exact Or.inl xw
    have outside : x ∉ insert z C := by
      intro h
      rcases mem_insert.mp h with rfl|c
      · rcases choice with ⟨rfl,_⟩|⟨_,rfl⟩
        · exact xw rfl
        exact xc (mem_insert_self _ _)
      exact xc (mem_insert_of_mem c)
    have xq : x ≠ q := fun eq => by
      subst x
      rcases choice with ⟨_,rfl⟩|⟨rfl,_⟩
      · exact xc (mem_insert_self _ _)
      exact xw rfl
    obtain ⟨i,io,hx⟩ := s.outside x outside
    exact Or.inr ⟨i,io,fun e => xq (mem_singleton.mp (bare ▸ (e ▸ hx))),hx⟩

omit [DecidableEq I] in
theorem flip : FourBank v (insert z C) (insert z F) P R A m p :=
  ⟨s.sep.symm,s.outsideM,s.outsideP,s.count,s.pair,
    fun i jo => s.bare i jo.symm,
    fun i jo => s.bank i jo.symm,
    fun i j hi hj => s.unique i j hi.symm hj.symm,
    fun i hi => s.seat i hi.symm,
    fun x hx => let ⟨j,hi,e⟩ := s.outside x hx; ⟨j,hi.symm,e⟩⟩

end FourBank
#print axioms FourBank.mount_private_third
end EFXNPlusFive.CommonTopMenu
