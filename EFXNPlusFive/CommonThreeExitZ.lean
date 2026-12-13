import EFXNPlusFive.CommonThreeAward

/-! [1843] §1. If the enlarged pair is cheap at t, send it to p instead. No price of the A ticket alone at t is assumed. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M U F : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s α : G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem Switch.central_parts (turn : R0.Switch V ρ l)
    (start : Starting v O t m a u d s) (ec : e ∈ C) :
    Parts ({s,w,e,a,u} : Finset G) {s} {w} {e,a,u} := by
  have sub := insert_subset ec (insert_subset (R0.pc R0.ap) (singleton_subset_iff.mpr R0.uc))
  exact ⟨fun _ => by simp only [mem_insert,mem_singleton],(Switch.s_parts R0 turn start).pt,
    fun _ yes mem => R0.start_free start ((mem_singleton.mp yes) ▸ sub mem),
    fun _ yes mem => R0.wc ((mem_singleton.mp yes) ▸ sub mem)⟩

theorem award_t (rack : ThreeRack v h D p t m U W) (parts : Parts U {s} {w} N)
    (pays : Pays v (fun n => v n h) D p (v p s))
    (mays : Pays v (fun n => v n h) D m (v m w))
    (tays : Pays v (fun n => v n h) D t (value v t N))
    (pn : Heads v p N (v p s)) (mn : Heads v m N (v m w))
    (other : ∀ n, OffThree p t m n → Heads v n N (value v n (W n))) : False := by
  have bare (i) {c : G} {S : Finset G} : Heads v i {c} (value v i S) :=
    bare_heads (sum_nonneg fun _ _ => R0.trial.nn _ _)
  apply R0.trial.no
  refine rack.finish R0.trial.nn _ _ _ parts ?_ ?_ tays ?_ ?_ ?_ ?_
  · simpa only [value,sum_singleton] using pays
  · simpa only [value,sum_singleton] using mays
  · exact ⟨bare _,by simpa only [value,sum_singleton] using pn⟩
  · exact ⟨bare _,by simpa only [value,sum_singleton] using mn⟩
  · exact ⟨bare _,bare _⟩
  exact fun n no nt => ⟨bare _,bare _,other n ⟨no,nt⟩⟩

theorem Switch.y_z_exit (turn : R0.Switch V ρ l) (prot : R0.Protection) (start : Starting v O t m a u d s)
    (run : Chosen v O d (InsideY v O t m) (fun D => D = {a,u}) {a,u} π)
    (paid_p : value v p {a,u} ≤ v p s) (ar : π r = d)
    (guard : ∀ i, OffThree p t m i → value v i {a,u} ≤ value v i (switched V π d {a,u} i))
    (path : Walk (OnSide (OffThree p t m) (Arc v (switched V π d {a,u}))) r n)
    (bid : value v n (switched V π d {a,u} n) < value v n {h,z}) : False := by
  let W := switched A π d {a,u}
  have agree (i) (yi : InsideY v O t m i) : W i = switched V π d {a,u} i := by
    have here := run.stays i yi
    simp only [W,switched,R0.pose.home _ here.1,turn.pose.home _ here.1]
  obtain ⟨W',rack,up,_⟩ := Switch.y_award R0 turn start run ar path bid
    (R0.positive_board start run.toMount) agree R0.zt R0.he (R0.distinct_pt R0.bp R0.zt).symm
  have layout := Switch.central_parts R0 turn start (R0.pc R0.bp)
  have shape : ({b,a,u} : Finset G) = insert u (O p) := by
    rw [R0.pp];ext c;simp only [mem_insert,mem_singleton];tauto
  rw [shape] at layout rack
  have gain := y_gain R0.pose.home start.path.1 run.toMount
  have arms (i) (oi : OffThree p t m i) : Heads v i (insert u (O p)) (value v i (W' i)) := by
    have more := (gain i).trans (up i)
    have old := (R0.pose.rise i).trans more
    apply pad_heads R0.trial.nn R0.pair ((R0.psource i).trans old)
    intro c cp
    by_cases ti : Home v O t i
    · rw [R0.pp] at cp
      rcases mem_insert.mp cp with eq|eq
      · rw [eq]
        exact (guard i oi).trans (by rw [←agree i ⟨ti,oi.2,oi.1.2⟩];exact up i)
      rw [mem_singleton.mp eq];exact (prot.other i ti).trans old
    exact (prot.mixed i ⟨oi.1.1,ti⟩ c cp).trans more
  have sponsor := (R0.private_prices prot start).2.1.le
  have sp := R0.floor.trans sponsor
  have ps : Pays v (fun n => v n h) (Alt O t g z) p (v p s) :=
    ⟨(R0.setup.cap p).trans sp,Heads.raise R0.p_bound ((R0.setup.cap p).trans sp)⟩
  have ms : Pays v (fun n => v n h) (Alt O t g z) m (v m w) :=
    ⟨R0.mh,Heads.raise R0.m_bound R0.mh⟩
  by_cases high : v t h ≤ value v t (insert u (O p))
  · have ts : Pays v (fun n => v n h) (Alt O t g z) t (value v t (insert u (O p))) :=
      ⟨high,heads_of_ge R0.trial.nn ((R0.low R0.zt R0.pose .refl).1.le.trans high)⟩
    apply R0.award_t rack layout ps ms ts _ prot.he arms
    apply pad_heads R0.trial.nn R0.pair sp
    intro c cp
    rw [R0.pp] at cp
    rcases mem_insert.mp cp with eq|eq
    · rwa [eq]
    rw [mem_singleton.mp eq,pair_comm]
    exact (major_pair R0.trial.nn R0.he (R0.highest.best p u R0.uc)).trans sponsor
  have cheap := (le_of_not_ge high).trans ((R0.setup.cap t).trans start.gains.le)
  have tp := (R0.setup.cap t).trans start.gains.le
  have pp := (R0.setup.cap p).trans (mono_value R0.trial.nn p (subset_insert u (O p)))
  have bare (i) {c : G} {S : Finset G} : Heads v i {c} (value v i S) :=
    bare_heads (sum_nonneg fun _ _ => R0.trial.nn _ _)
  apply R0.trial.no
  refine rack.finish R0.trial.nn _ _ _ layout.reverse
    ⟨pp,Heads.raise R0.p_bound pp⟩ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [value,sum_singleton] using ms
  · rw [value,sum_singleton]
    exact ⟨tp,Heads.raise (R0.alt_heads R0.zt t) start.gains.le⟩
  · exact ⟨bare _,bare _⟩
  · exact ⟨by simpa only [value,sum_singleton] using prot.he,bare _⟩
  · exact ⟨by rw [value,sum_singleton];exact heads_of_ge R0.trial.nn cheap,bare _⟩
  exact fun i oi it => ⟨arms i ⟨oi,it⟩,bare _,bare _⟩

end Rivals
#print axioms Rivals.Switch.y_z_exit
end EFXNPlusFive.CommonTopMenu
