import EFXNPlusFive.SingleFloor
import EFXNPlusFive.ExchangeMarket
import EFXNPlusFive.HighStationary

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous.Single
open Finset Quartet ProtectedStop Exchange
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}

variable {D L : Finset I} {F H : I → ℝ}
  {U V A : I → Finset G} {S Z : Finset G} {σ : Equiv.Perm I}
  {α β : ℝ}

def Novel (B : I → Finset G) (ρ i : I) (T : Finset G) :=
  ∀ r ∈ rows ρ i, B r ≠ T

def Tables (v : I → G → ℝ) (ρ i : I) (B : I → Finset G) (k j : I) (P Q : Finset G) :=
  Sold v (rows ρ i) (old v B) (pairBook B k j P Q)

theorem Sold.upgrade (s : Sold v D F A) (i : I) (T : Finset G)
    (le : ∀ a, value v a (A i) ≤ value v a T) :
    Sold v D F (Function.update A i T) := by
  obtain ⟨σ,fix,pay⟩ := s
  refine ⟨σ,fix,?_⟩
  intro a ad
  by_cases eq : σ a = i
  · rw [eq,Function.update_self]
    have h := pay _ ad
    rw [eq] at h
    exact h.trans (le a)
  rw [Function.update_of_ne eq]
  exact pay _ ad

theorem flip_pair (kd : k ∈ D) (jd : j ∈ D) (kj : k ≠ j)
    (s : Sold v D F (pairBook B k j P Q)) :
    Sold v D F (pairBook B k j Q P) := by
  obtain ⟨U,shown,pay⟩ := s.showing
  exact (swap_pair shown kd jd kj).sold pay

namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem k_rows (kr : Walk (Edge v ρ B) k r) : r ∈ rows ρ i :=
  mem_rows.mpr ⟨walk_away kr s.knr,
    fun e => s.ik.symm (source_only s.srcI.2.1 (e ▸ kr))⟩

theorem j_rows (jr : Walk (Edge v ρ B) j r) : r ∈ rows ρ i :=
  mem_rows.mpr ⟨walk_away jr s.jnr,
    fun e => s.ij.symm (source_only s.srcI.2.1 (e ▸ jr))⟩

theorem pair_play (a : Via v ρ B k P) (b : Via v ρ B j Q)
    (no : ¬Via v ρ B j P ∨ ¬Via v ρ B k Q) :
    Tables v ρ i B k j P Q := by
  obtain ⟨t,dem,kt⟩ := a
  obtain ⟨w,dem',jw⟩ := b
  have sep : Separated (Edge v ρ B) k t j w :=
    no.imp (fun h jt => h ⟨t,dem,jt⟩) (fun h kw => h ⟨w,dem',kw⟩)
  exact two_routes s.clear kt jw sep (fun _ kr _ => s.k_rows kr) (fun _ jr _ => s.j_rows jr)
    (by rw [pair_at_k s.kj]; exact dem.2.le)
    (by rw [pair_at_j]; exact dem'.2.le)
    (fun _ _ rk rj => pair_other rk rj)

theorem both : Tables v ρ i B k j {f,c} {u,d} := by
  obtain ⟨t,ft⟩ := s.V
  obtain ⟨r,ur⟩ := s.flip.U
  exact s.pair_play ⟨t,⟨ft.away,ft.gain⟩,ft.path⟩ ⟨r,⟨ur.away,ur.gain⟩,ur.path⟩
    (Or.inl (s.onlyK.ban s.srcJ s.kj.symm))

/-- A single paid k path plus an explicitly repriced stationary j.
The price at j can be zero in a lower comparison, not in a final map. -/
theorem one_play (a : Via v ρ B k P)
    (weak : ∀ r ∈ rows ρ i, r ≠ j → F r ≤ old v B r)
    (paid : F j ≤ value v j Q) :
    Sold v (rows ρ i) F (pairBook B k j P Q) := by
  obtain ⟨t,dem,kt⟩ := a
  obtain ⟨σ,path⟩ := route s.clear kt
  have fix : Within (rows ρ i) σ := by
    intro a ad
    by_contra ne
    exact ad (s.k_rows (path.along _ ne).1)
  have hj : σ j = j := by
    by_contra ne
    exact s.kj (source_only s.srcJ.2.1 (path.along _ ne).1)
  refine ⟨σ,fix,?_⟩
  intro r rd
  by_cases rj : r = j
  · rw [rj,hj,pair_at_j]; exact paid
  apply le_trans (weak _ rd rj)
  by_cases rt : r = t
  · rw [rt,path.endslot,pair_at_k s.kj]; exact dem.2.le
  have rk' : σ r ≠ k := fun e => rt (σ.injective (e.trans path.endslot.symm))
  have rj' : σ r ≠ j := fun e => rj (σ.injective (e.trans hj.symm))
  rw [pair_other rk' rj']
  exact keep_old (path.loose _ rt)

theorem add_release (sb : Sold v (rows ρ i) F (pairBook B k j P Q))
    (rk : r ≠ k) (rj : r ≠ j) (sub : B r ⊆ T) :
    Sold v (rows ρ i) F (extra B k j r P Q T) := by
  apply Sold.upgrade sb
  intro a
  rw [pair_other rk rj]
  exact v_mono v s.nn _ sub

theorem novel_free (ct : c ∈ T) : Novel B ρ i T :=
  fun r _ he => s.deck.free r (he.symm ▸ ct)

theorem novel_cross (ia : a ≠ n) (la : l ∈ B a) (mn : m ∈ B n)
    (lt : l ∈ T) (mt : m ∈ T) : Novel B ρ i T := by
  intro r _ eq
  have lr : l ∈ B r := eq.symm ▸ lt
  have mr : m ∈ B r := eq.symm ▸ mt
  exact ia ((s.deck.distinct la lr).trans (s.deck.distinct mr mn))

theorem novelT : Novel B ρ i {x,y,b} := s.novel_cross s.ik s.bi s.xk (by simp) (by simp)
theorem novelU : Novel B ρ i {x,y,z} := s.novel_cross s.kj s.xk s.zj (by simp) (by simp)
theorem novelS : Novel B ρ i {x,b,z} := s.novel_cross s.ik s.bi s.xk (by simp) (by simp)
theorem novelJ : Novel B ρ i {u,z} := s.novel_cross s.ij s.ui s.zj (by simp) (by simp)
theorem novelL : Novel B ρ i {f,b} := s.novel_cross s.ij s.bi s.fj (by simp) (by simp)
theorem novelN : Novel B ρ i {f,y} := s.novel_cross s.kj s.yk s.fj (by simp) (by simp)
theorem novelP : Novel B ρ i {u,d} := s.flip.novel_free (by simp)
theorem novelK : Novel B ρ i {f,c} := s.novel_free (by simp)

theorem buyer_at (shown : Shown (rows ρ i) A U) (pay : Pays v (rows ρ i) (old v B) U)
    (rd : r ∈ rows ρ i) (nov : Novel B ρ i (A r)) : Bid v ρ B (A r) := by
  obtain ⟨σ,fix,eq⟩ := shown
  have td := fix.symm.mem rd
  have le := pay _ td
  rw [eq,σ.apply_symm_apply] at le
  exact ⟨_,(mem_rows.mp td).1,lt_of_le_of_ne le (fun e => nov _ td (s.gen _ e))⟩

theorem two_info (sale : Tables v ρ i B k j P Q)
    (nov : Novel B ρ i P) (nov' : Novel B ρ i Q) :
    Bid v ρ B P ∧ Bid v ρ B Q ∧
    (Via v ρ B k P ∨ Via v ρ B k Q) ∧ (Via v ρ B j P ∨ Via v ρ B j Q) := by
  obtain ⟨σ,fix,pay⟩ := sale
  have chain : Chains (Edge v ρ B) (rows ρ i) {k,j} σ := by
    refine chains_of_sale s.deck s.gen (by simp) ?_ fix pay
    intro a _ na
    simp only [mem_insert,mem_singleton,not_or] at na
    exact pair_other na.1 na.2
  have each (r : I) (rd : r ∈ rows ρ i) (novel : Novel B ρ i (pairBook B k j P Q r)) :
      Demand v ρ B (pairBook B k j P Q r) (σ.symm r) := by
    have td := fix.symm.mem rd
    have le := pay _ td
    rw [σ.apply_symm_apply] at le
    exact ⟨(mem_rows.mp td).1,lt_of_le_of_ne le (fun eq => novel _ td (s.gen _ eq))⟩
  have pk := each k s.kd (by rwa [pair_at_k s.kj])
  have qj := each j s.jd (by rwa [pair_at_j])
  rw [pair_at_k s.kj] at pk
  rw [pair_at_j] at qj
  have start {r : I} (rd : r ∈ rows ρ i) (mem : r ∈ ({k,j} : Finset I)) :
      Via v ρ B r P ∨ Via v ρ B r Q := by
    obtain ⟨a,am,_,path⟩ := chain.initial rd mem s.clear
    simp only [mem_insert,mem_singleton] at am
    rcases am with rfl|rfl
    · exact Or.inl ⟨_,pk,path⟩
    · exact Or.inr ⟨_,qj,path⟩
  exact ⟨⟨_,pk⟩,⟨_,qj⟩,start s.kd (by simp),start s.jd (by simp)⟩

theorem impossible_k (nov : Novel B ρ i P) (nov' : Novel B ρ i Q)
    (kp : Only v ρ B k P) (kq : Only v ρ B k Q) :
    ¬Tables v ρ i B k j P Q := by
  intro sale
  exact (s.two_info sale nov nov').2.2.2.elim
    (kp.ban s.srcJ s.kj.symm) (kq.ban s.srcJ s.kj.symm)

theorem impossible_j (nov : Novel B ρ i P) (nov' : Novel B ρ i Q)
    (jp : Only v ρ B j P) (jq : Only v ρ B j Q) :
    ¬Tables v ρ i B k j P Q := by
  intro sale
  exact (s.two_info sale nov nov').2.2.1.elim
    (jp.ban s.srcK s.kj) (jq.ban s.srcK s.kj)

theorem via_J (sale : Tables v ρ i B k j {x,y,b} {f,c}) : Via v ρ B j {x,y,b} :=
  (s.two_info sale s.novelT s.novelK).2.2.2.resolve_right (s.onlyK.ban s.srcJ s.kj.symm)

theorem via_N (sale : Tables v ρ i B k j {x,b,z} {u,d}) : Via v ρ B k {x,b,z} :=
  (s.two_info sale s.novelS s.novelP).2.2.1.resolve_right (s.onlyP.ban s.srcK s.kj)

theorem via_S (sale : Tables v ρ i B k j {x,b,z} {f,c}) : Via v ρ B j {x,b,z} :=
  (s.two_info sale s.novelS s.novelK).2.2.2.resolve_right (s.onlyK.ban s.srcJ s.kj.symm)

theorem not_b (sale : Tables v ρ i B k j {x,b,z} {f,c}) : ¬ Bid v ρ B {u,y} :=
  fun bid => s.no_j_S bid (s.via_S sale)

end Arena
end
#print axioms Arena.both
#print axioms Arena.one_play
#print axioms Arena.two_info
#print axioms Arena.not_b
end EFXNPlusFive.Homogeneous.Single
