import EFXNPlusFive.CommonRivalCrossFinish
import EFXNPlusFive.CommonRivalCut

/-! Every strict expanded-alternate head must be reached from its
actual deposited alternate. Outside suppliers are physical singletons,
not new assumed price sources. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O A B : I → Finset G} {C J : Finset G} {rank : I → ℕ}
  {h u g a b z x y w q f : G} {p t m i j k l : I} {σ τ : Equiv.Perm I}

set_option maxHeartbeats 1000000
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem armset_core (e : G) (mem : e ∈ insert b (insert g (O t))) : e ∈ C := by
  rcases mem_insert.mp mem with rfl|he
  · exact (R0.paid.active p (by simp)).2 R0.bp
  rcases mem_insert.mp he with rfl|he
  · exact R0.spare.mem
  exact (R0.paid.active t (by simp)).2 he

theorem m_triplet (sub : J ⊆ insert b (insert g (O t))) (size : J.card = 3) :
    Heads v m J (v m w) := by
  intro r hr
  have sub' := (erase_subset r J).trans sub
  obtain ⟨e,d,ed,eq⟩ := card_eq_two.mp (show (J.erase r).card = 2 by rw [card_erase_of_mem hr,size])
  rw [eq] at sub' ⊢
  have es := sub' (mem_insert_self e {d})
  have ds := sub' (mem_insert_of_mem (mem_singleton_self d))
  have hB := (R0.dear (.inl rfl)).le
  by_cases eb : e = b
  · rw [eb,pair_comm]
    exact (major_pair R0.trial.nn R0.he (R0.highest.best m d (R0.armset_core d ds))).trans hB
  by_cases db : d = b
  · rw [db]
    exact (major_pair R0.trial.nn R0.he (R0.highest.best m e (R0.armset_core e es))).trans hB
  exact (mono_value R0.trial.nn m (insert_subset (mem_insert.mp es |>.resolve_left eb)
    (singleton_subset_iff.mpr (mem_insert.mp ds |>.resolve_left db)))).trans R0.mquad

theorem quad_confined (lx : InX v O p t l) (ff : f ∈ insert b (Alt O t g z))
    (bid : value v l (A l) < value v l ((insert b (Alt O t g z)).erase f)) :
    Walk (XArrow v O A p t) i l := by
  classical
  by_contra out
  obtain ⟨r,L,rx,ri,lc,bare,paidL,path,_⟩ := R0.x_bare_source R0.slot lx out
  have cut := R0.cut_price R0.slot rx ri bare (fun l lp => by simpa [value] using paidL l lp)
  obtain ⟨n,_,path1,ask⟩ := R0.exit
  have hc := R0.highest.label
  have zc := (R0.paid.active t (by simp)).2 R0.zt
  have ac := (R0.paid.active p (by simp)).2 R0.ap
  let D := Alt O t g z
  let Q := insert b D
  let J := Q.erase f
  have sz := R0.alt_three R0.zt
  obtain ⟨subD,zd,dm,dp,_⟩ := R0.toTwoLow.stock_for_objection R0.zt
  have bD : b ∉ D := fun e => disjoint_left.mp dp e R0.bp
  have hd : h ∉ D := fun e => disjoint_left.mp dm e R0.toTwoLow.at_m
  have q4 : Q.card = 4 := by rw [show Q = insert b D from rfl,card_insert_of_notMem bD]; exact congrArg (· + 1) sz
  have j3 : J.card = 3 := by rw [show J = Q.erase f from rfl,card_erase_of_mem ff,q4]
  have baseSub : Q ⊆ insert b (insert g (O t)) :=
    insert_subset_insert b (insert_subset_insert g (erase_subset ..))
  have sub : J ⊆ insert b (insert g (O t)) := (erase_subset _ _).trans baseSub
  have Hdis (e : G) (he : e ∈ ({h,z} : Finset G)) : e ∉ Q := by
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · simp [Q,R0.he,hd]
    intro hit
    exact (mem_insert.mp (show e ∈ insert b D from hit)).elim
      (R0.distinct_pt R0.bp R0.zt).symm (show e ∉ D from zd)
  have want : value v n (A n) ≤ value v n {h,z} :=
    ask.le.trans (major_pair R0.trial.nn (R0.hz_ne R0.zt) (R0.highest.best n a ac))
  apply R0.two_x_finish (J:=J) (pad:=f) path1 want rx bare lc path out bid.le
    (fun l lp => by simpa [value] using paidL l lp) cut zc (R0.armset_core f (baseSub ff))
    (fun e he => R0.armset_core e (sub he)) _ _ (fun hit => (mem_erase.mp hit).1 rfl)
      (R0.f_guard R0.initial sub j3) (R0.m_triplet sub j3)
  · intro e
    have eq : insert f J = Q := insert_erase ff
    rw [eq]
    simp only [Q,D,Alt,mem_insert,mem_singleton]
    tauto
  · intro e he
    have core : e ∈ C := by
      rcases mem_insert.mp he with rfl|eq
      · exact hc
      exact (mem_singleton.mp eq).symm ▸ zc
    intro takes
    rcases mem_insert.mp takes with rfl|takes
    · exact R0.wc core
    have eq : insert f J = Q := insert_erase ff
    exact Hdis e he (eq ▸ takes)

end Rivals
#print axioms Rivals.quad_confined
end EFXNPlusFive.CommonTopMenu
