import EFXNPlusFive.SingleArena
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

def Demand (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (T : Finset G) (t : I) :=
  t ≠ ρ ∧ value v t (B t) < value v t T

def Via (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (r : I) (T : Finset G) :=
  ∃ t, Demand v ρ B T t ∧ Walk (Edge v ρ B) r t

def Only (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (r : I) (T : Finset G) :=
  ∀ i, i ≠ ρ → Source v ρ B i → Via v ρ B i T → i = r

def SeatsPay (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (T : Finset G) :=
  ∀ i, i ≠ ρ → value v i T ≤ value v i (B i)

def Covered (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (h : G)
    (i : I) (T : Finset G) :=
  Paid v ρ B T ∧ (∀ g ∈ T, value v ρ (T.erase g) ≤ v ρ h) ∧
    (∀ g ∈ T, value v i (T.erase g) ≤ v i h)

theorem Only.path (h : Only v ρ B r T) (clr : Clear (Edge v ρ B)) (dem : Demand v ρ B T t) :
    Walk (Edge v ρ B) r t := by
  obtain ⟨u,un,src,p⟩ := ordinary_origin clr dem.1
  exact h _ un src ⟨t,dem,p⟩ ▸ p

theorem Only.ban (h : Only v ρ B r T) (src : PairSource v ρ B j) (ne : j ≠ r) :
    ¬Via v ρ B j T := fun via => ne (h j src.1 src.2.1 via)

theorem Only.miss (h : Only v ρ B r T) (src : PairSource v ρ B j) (ne : j ≠ r)
    (dem : Demand v ρ B T t) : ¬Walk (Edge v ρ B) j t :=
  fun w => h.ban src ne ⟨t,dem,w⟩

namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem debt_covered (dt : Debt v C ρ B h x y b z l T) :
    Covered v ρ B h i T :=
  ⟨dt.paid,dt.cap,fun g _ => (v_mono _ s.nn _ (erase_subset g _)).trans (s.low_debt dt).le⟩

theorem pair_covered (lC : l ∈ C) (mC : m ∈ C) (lm : l ≠ m) :
    Covered v ρ B h i {l,m} := by
  have old : Safe v (old v B) {l,m} :=
    safe_two lm (fun a => s.deck.paid a l lC) (fun a => s.deck.paid a m mC)
  have price : Safe v (fun a => if a = i ∨ a = ρ then v a h else value v a (B a)) {l,m} := by
    have le (q : G) (qc : q ∈ C) (a : I) :
        v a q ≤ if a = i ∨ a = ρ then v a h else value v a (B a) := by
      split
      · rename_i ht
        rcases ht with rfl|rfl
        · exact s.highI.2 _ qc
        · exact s.deck.peak.2 _ qc
      exact s.deck.paid _ _ qc
    exact safe_two lm (le _ lC) (le _ mC)
  exact ⟨fun a _ => old a,by simpa using price ρ,by simpa using price i⟩

theorem before (r : I) (rn : r ≠ ρ) (src : Source v ρ B r)
    (rk : r ≠ k) (rj : r ≠ j) :
    r = i ∨ ∃ m ∉ C, B r = {m} := by
  rcases s.deck.form r rn with bare|⟨two,_⟩
  · exact Or.inr bare
  have hr := mem_sources.mpr (show PairSource v ρ B r from ⟨rn,src,two⟩)
  rw [cycle_sources s.deck s.hc s.tri s.ik s.ij s.kj,mem_insert,mem_insert,mem_singleton] at hr
  exact Or.inl (hr.resolve_right (fun h => h.elim rk rj))

/-- A nonmarket source cannot support any affordable three-article
decomposition alongside k and j. For a bare source the unchanged
stationary i explicitly accepts h and the unused label. -/
theorem external (rn : r ≠ ρ) (src : Source v ρ B r)
    (rk : r ≠ k) (rj : r ≠ j) (rt : Walk (Edge v ρ B) r t)
    (kw : Walk (Edge v ρ B) k w) (ja : Walk (Edge v ρ B) j a)
    (sk : Separated (Edge v ρ B) r t k w) (sj : Separated (Edge v ρ B) r t j a)
    (skj : Separated (Edge v ρ B) k w j a)
    (wt : value v t (B t) ≤ value v t T) (wp : value v w (B w) ≤ value v w P)
    (wq : value v a (B a) ≤ value v a Q)
    (lC : l ∈ C) (lh : l ≠ h)
    (bal : ∀ g, mark T g + mark P g + mark Q g + bit l g =
      mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g)
    (ct : Covered v ρ B h i T) (cp : Covered v ρ B h i P) (cq : Covered v ρ B h i Q) :
    False := by
  have tn := walk_away rt rn
  have wn := walk_away kw s.knr
  have an := walk_away ja s.jnr
  apply s.no
  by_cases ri : r = i
  · subst r
    have hr := in_packet s.nn ρ (show h ∈ ({h,l} : Finset G) by simp)
    have guard {Y : Finset G} (cy : Covered v ρ B h i Y) : Safe v (cost v ρ B {h,l}) Y :=
      fun m g gy => lift_cost ((cy.2.1 g gy).trans hr) (fun n nn => cy.1 n nn g gy) m
    refine s.deck.fill3 s.nn s.clear s.inr s.knr s.jnr tn wn an rt kw ja sk sj skj
      hr wt wp wq ?_ (s.deck.safe_pair hr s.deck.peak.1 lC lh.symm) (guard ct)
      (guard cp) (guard cq)
    intro g
    rw [mark_two lh.symm]
    have := bal g
    omega
  obtain ⟨m,mC,rm⟩ := (s.before _ rn src rk rj).resolve_left ri
  let F := fun a => if a = i ∨ a = ρ then v a h else value v a (B a)
  have floor (a : I) (g : G) (gc : g ∈ C) : v a g ≤ F a := by
    unfold F
    split
    · rename_i h'
      rcases h' with rfl|rfl
      · exact s.highI.2 g gc
      · exact s.deck.peak.2 g gc
    exact s.deck.paid _ _ gc
  have old (a : I) : F a ≤ value v a (B a) := by
    unfold F
    split
    · exact s.deck.paid _ _ s.deck.peak.1
    exact le_rfl
  have covered {Y : Finset G} (cy : Covered v ρ B h i Y) : Safe v F Y := by
    intro n g gy
    by_cases ni : n = i
    · subst n; simpa [F] using cy.2.2 g gy
    by_cases nr : n = ρ
    · subst n; simpa [F] using cy.2.1 g gy
    simpa [F,ni,nr] using cy.1 n nr g gy
  have hr : F ρ ≤ value v ρ {m} := by
    have e := s.deck.expensive s.nn s.clear s.no rn src rm
    simpa [F,v_one] using (in_packet s.nn ρ (show h ∈ ({h,d} : Finset G) by simp)).trans e.le
  have hi : F i ≤ value v i {h,l} := by
    simpa [F] using in_packet s.nn i (show h ∈ ({h,l} : Finset G) by simp)
  refine s.deck.fill3_stationary_floor s.nn s.clear rn s.knr s.jnr s.inr rk rj s.kj
    ri s.ik.symm s.ij.symm tn wn an s.srcI.2.1 rt kw ja sk sj skj F floor (fun n _ _ => old n)
    hr ((old t).trans wt) ((old w).trans wp) ((old a).trans wq) hi ?_
    (safe_packet_floor s.nn s.deck.peak.1 floor (Or.inl ⟨m,mC,rfl⟩))
    (covered ct) (covered cp) (covered cq)
    (safe_packet_floor s.nn s.deck.peak.1 floor (pair_pkt s.deck.peak.1 lC lh.symm))
  intro g
  rw [rm,mark_two lh.symm]
  have := bal g
  omega

theorem debt_origins (dt : Debt v C ρ B h x y b z l T)
    (rn : r ≠ ρ) (src : Source v ρ B r) (via : Via v ρ B r T) : r = k ∨ r = j := by
  by_contra! h
  obtain ⟨rk,rj⟩ := h
  obtain ⟨t,dem,path⟩ := via
  obtain ⟨w,fw⟩ := s.V
  obtain ⟨a,ua⟩ := s.flip.U
  refine s.external rn src rk rj path fw.path ua.path
    (Or.inr fun rw => rk (fw.origin r rn src rw))
    (Or.inr fun ra => rj (ua.origin r rn src ra))
    (Or.inr (ua.exclude s.srcK s.kj)) dem.2.le fw.gain.le ua.gain.le dt.active dt.away ?_
    (s.debt_covered dt) (s.pair_covered s.fC s.deck.pc s.fc)
    (s.pair_covered s.uC s.deck.pd s.ud)
  intro g
  rw [s.Xi,s.Xk,s.Xj,mark_two s.fc,mark_two s.ud,mark_two s.ub,mark_two s.xy,mark_two s.fz]
  have := dt.stock g
  omega

theorem debt_paths (dt : Debt v C ρ B h x y b z l T) (dem : Demand v ρ B T t) :
    Walk (Edge v ρ B) k t ∨ Walk (Edge v ρ B) j t := by
  obtain ⟨r,rn,src,path⟩ := ordinary_origin s.clear dem.1
  rcases s.debt_origins dt rn src ⟨t,dem,path⟩ with rk | rj
  · exact Or.inl (rk ▸ path)
  · exact Or.inr (rj ▸ path)

theorem onlyU : Only v ρ B k {x,y,z} := by
  intro r rn src via
  apply (s.debt_origins s.debtU rn src via).resolve_right
  intro rj
  subst r
  obtain ⟨t,dem,jt⟩ := via
  exact dem.2.not_ge ((s.j_U jt).le.trans (s.deck.paid _ _ s.deck.peak.1))

theorem paidN_all : SeatsPay v ρ B {y,b,z} := by
  intro t tn
  by_contra! win
  rcases s.debt_paths s.debtN ⟨tn,win⟩ with kt|jt
  · exact win.not_ge (s.k_N _ kt)
  · exact win.not_ge (s.j_N _ jt)

theorem onlyP : Only v ρ B j {u,d} := by
  rintro r rn src ⟨t,⟨tn,win⟩,rt⟩
  exact (s.flip.u_arc tn ⟨s.ui,win⟩).origin _ rn src rt

theorem onlyK : Only v ρ B k {f,c} := by
  rintro r rn src ⟨t,⟨tn,win⟩,rt⟩
  exact (s.f_arc tn ⟨s.fj,win⟩).origin _ rn src rt

theorem U_via : Via v ρ B k {x,y,z} := by
  have ne : ({x,y} : Finset G) ≠ {x,y,z} := by
    intro he
    have zm : z ∈ ({x,y} : Finset G) := he.symm ▸ (show z ∈ ({x,y,z} : Finset G) by simp)
    simp [s.xz.symm,s.yz.symm] at zm
  have le := v_mono v s.nn k (show ({x,y} : Finset G) ⊆ {x,y,z} from
    pair_subset (by simp) (by simp))
  exact ⟨k,⟨s.knr,by rw [s.Xk]; exact lt_of_le_of_ne le (fun e => ne (s.gen _ e))⟩,.refl⟩

end Arena
end
#print axioms Arena.external
#print axioms Arena.debt_origins
#print axioms Arena.onlyU
#print axioms Arena.paidN_all
end EFXNPlusFive.Homogeneous.Single
