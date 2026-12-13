import EFXNPlusFive.ProtectedReduction

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous
open Finset PaidFour Quartet ProtectedStop
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P D : Finset I} {B : I → Finset G}
  {h c d x y : G} {ρ i j r t : I} {p : I → ℕ}


variable {a b u : I} {q : G} {R T : Finset G}


variable {l m n f g : G} {w : I}


variable {M : Finset I} {A U : I → Finset G} {e k : G} {p' : I → ℕ}


variable {z α β : G} 

namespace Round

variable (s : Round v C D h ρ M U b a t B c d x y p)
  (rs : Round v C D h ρ M U a b u A e k f g p')
  (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
  (gen : ∀ i, Function.Injective (value v i))
  (all : Rounds v C D h ρ M U)

include s rs

theorem common_fixed (im : i ∉ M) : B i = A i :=
  (s.first.fixed i im).trans (rs.first.fixed _ im).symm

theorem common_d (id : i ∈ D) : B i = A i :=
  s.common_fixed rs (fun he => s.outside_mobile he id)

theorem inside_transfer (id : i ∈ D) (path : Walk (Edge v ρ B) i j) :
    Walk (Edge v ρ A) i j := by
  have stays {w} (pw : Walk (Edge v ρ B) i w) : w ∈ D :=
    by_contra fun wd => s.no_entry id wd pw
  induction path with
  | refl => exact .refl
  | @tail j l ij jl ih =>
    refine ih.tail ⟨jl.1,jl.2.1,?_⟩
    rw [← s.common_d rs (stays ij),← s.common_d rs (stays (ij.tail jl))]
    exact jl.2.2

omit rs in
theorem d_stays (ld : l ≠ d) (le : v b l ≤ v b x) :
    value v b {l,d} ≤ value v b (B b) := by
  rw [s.stop.packet,v_two _ _ ld,v_two _ _ s.stop.xy]
  exact add_le_add le (s.opt.arm_pad s.deck.flip s.bn s.stop.packet s.stop.xy)

include nn no all
theorem via_d (bw : Walk (Edge v ρ B) b w) (ld : l ≠ d)
    (le : v b l ≤ v b x) (win : value v w (B w) < value v w {l,d}) :
    Walk (Edge v ρ A) b w ∧ value v w (A w) ≤ value v w {l,d} := by
  have wb : w ≠ b := by
    rintro rfl
    exact win.not_ge (s.d_stays ld le)
  refine ⟨s.transfer nn no all rs.deck rs.first.fixed bw,?_⟩
  rw [← s.common_fixed rs (s.fixed_endpoint nn no all bw wb)]
  exact win.le

/-- Finish against the opposite round, recycling the actual activity
at d. Both old mobile packets are discharged. Any third paired donor
remains physically the same on D, including its whole path to a buyer. -/
theorem transfer_shift (jn : j ≠ ρ) (jd : j ∉ D)
    (aj : Walk (Edge v ρ A) a j) (nb : ¬Walk (Edge v ρ A) b j)
    (hr : v ρ h ≤ value v ρ R) (win : value v j (A j) ≤ value v j T)
    (bal : ∀ i, mark R i + mark T i + bit d i =
      mark (A a) i + mark (A b) i + bit e i + bit k i)
    (headR : Safe v (cost v ρ A R) R) (headT : Safe v (cost v ρ A R) T) :
    ∃ alloc : OwnerMap I G, IsEFX v alloc := by
  rcases s.stop.next with ⟨w,wn,bw,win'⟩ | ⟨i,l,w,ps,wn,bw,req⟩
  · have hd := s.deck.flip.ch.symm
    obtain ⟨bw',gain⟩ := s.via_d rs nn no all bw hd s.stop.badHolder.le win'
    refine rs.deck.fill2 nn rs.clear rs.bn rs.an jn wn aj bw' nb hr win gain ?_
      headR headT (rs.deck.safe_pair hr s.deck.peak.1 s.deck.pd hd)
    intro g'
    rw [mark_two hd]
    have := bal g'
    omega
  obtain ⟨m,lm,ei⟩ := pair_mate ps.2.2 req.1
  have noIW := s.opt.no_self s.deck.flip ps.1 wn ei lm req.2
  have ia : i ≠ a := fun he => s.stop.noPaired b w l s.stop.last bw (he ▸ req)
  have ib : i ≠ b := fun he => noIW (he.symm ▸ bw)
  have id : i ∈ D := by
    by_contra nd
    have io := mem_sdiff.mpr (show i ∈ chargedRows C B ∧ i ∉ D from ⟨s.cut.paired ps.2.2,nd⟩)
    rw [s.exterior,mem_insert,mem_singleton] at io
    exact ib (io.resolve_left ia)
  obtain ⟨lc,mc,_,mh,_,_,ld,_⟩ := s.deck.pair_info ps.1 ei lm
  have ly := s.deck.no_cross ib req.1 (show y ∈ B b by simp [s.stop.packet])
  have le := (s.stop.active_bound s.cut s.deck s.opt nn no l lc).resolve_left ly
  obtain ⟨bw',gain⟩ := s.via_d rs nn no all bw ld le req.2
  have eA := (rs.common_d s id).trans ei
  have gainI : value v i (A i) ≤ value v i {h,m} := by
    rw [eA,v_two _ _ lm,v_two _ _ mh.symm]
    exact add_le_add ((s.cut.cut.common _ id).2 _ lc) le_rfl
  refine rs.deck.fill3 nn rs.clear rs.bn rs.an ps.1 jn wn ps.1 aj bw'
    (show Walk (Edge v ρ A) i i from .refl) (Or.inl nb) (Or.inl (rs.no_entry id jd))
    (Or.inl fun iw => noIW (rs.inside_transfer s id iw))
    hr win gain gainI ?_ headR headT (rs.deck.safe_pair hr lc s.deck.pd ld)
    (rs.deck.safe_pair hr s.deck.peak.1 mc mh.symm)
  intro p₀
  rw [eA,mark_two lm,mark_two ld,mark_two mh.symm]
  have := bal p₀
  omega

end Round
end
#print axioms Round.inside_transfer
#print axioms Round.transfer_shift
end EFXNPlusFive.Homogeneous
