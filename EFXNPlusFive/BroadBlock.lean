import EFXNPlusFive.BroadTake

/-! Three overload types. In the complementary two-arm case the
first row may take either arm, and the price drop at j is paid from
the two arms together; no preferred pad is assumed. -/
namespace EFXNPlusFive.Homogeneous.Broad
open Finset Quartet Exchange Single
open ProtectedStop (PairSource Sole CycleFrame Cycle PhysicalOffer Offered BroadFrame
  source_only three_charged_rows high_cone named_pair walk_away)

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}
  {D L : Finset I} {F H : I → ℝ} {U V A : I → Finset G} {S Z : Finset G}
  {σ : Equiv.Perm I} {α β : ℝ}


theorem winner3 (a b c : ℝ) :
    ∃ α, a ≤ α ∧ b ≤ α ∧ c ≤ α ∧ (α = a ∨ α = b ∨ α = c) := by
  refine ⟨max a (max b c),le_max_left _ _,le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_right _ _),?_⟩
  rcases max_choice a (max b c) with e|e
  · exact Or.inl e
  right; rw [e]; exact max_choice b c

theorem winner4 (a b c d : ℝ) :
    ∃ α, a ≤ α ∧ b ≤ α ∧ c ≤ α ∧ d ≤ α ∧ (α = a ∨ α = b ∨ α = c ∨ α = d) := by
  obtain ⟨β,hb,hc,hd,eq⟩ := winner3 b c d
  refine ⟨max a β,le_max_left _ _,le_max_of_le_right hb,le_max_of_le_right hc,
    le_max_of_le_right hd,?_⟩
  rcases max_choice a β with e|e
  · exact Or.inl e
  right; rw [e]; exact eq


namespace Load
variable (s : Load v C h ρ B c d p i k j r q l R S T)
include s

theorem opposite (nr : Novel B ρ i R) (cr : Certified v ρ B h i k j R)
    (ks : Via v ρ B k S) (os : Only v ρ B k S)
    (jt : Via v ρ B j T)
    (is' : ∀ α, value v i T ≤ α → Face v i α S)
    (jt' : ∀ α, value v j S ≤ α → Face v j α T) : False := by
  obtain ⟨α,pr,pt,pz,eq⟩ := winner3 (value v i R) (value v i T) (value v i {q,l})
  have fr := Face.of_full s.nn pr
  have fs := is' _ pt
  have ft := Face.of_full s.nn pt
  have fz := Face.of_full s.nn pz
  rcases eq with rfl|rfl|rfl
  · exact s.take ⟨fr,fs,ft,fz⟩ (s.pair_play ks jt (Or.inl (os.ban s.srcJ s.kj.symm)))
  · obtain ⟨w,dem⟩ := s.bid nr
    rcases cr.paths w dem with kw|jw
    · exact s.tail.swap.take_pick ⟨ft,fr,fs,fz⟩ ⟨w,dem,kw⟩ ks
        (fun α _ ps _ => jt' α ps)
    · exact s.tail.swap.take ⟨ft,fr,fs,fz⟩
        (flip_pair s.kd s.jd s.kj (s.pair_play ks ⟨w,dem,jw⟩
          (Or.inl (os.ban s.srcJ s.kj.symm))))
  · exact s.keep ⟨fr,fs,ft,fz⟩

theorem doubleK (nr : Novel B ρ i R) (ns : Novel B ρ i S) (nt : Novel B ρ i T)
    (os : Only v ρ B k S) (ot : Only v ρ B k T)
    (jr : ∀ α, value v j S ≤ α → value v j T ≤ α → Face v j α R) : False := by
  have jR := s.direction nr ns nt os ot
  have kS := (s.swap.bid ns).via s.clear os
  have kT := (s.tail.swap.bid nt).via s.clear ot
  obtain ⟨α,pr,ps,pt,pz,eq⟩ := winner4 (value v i R) (value v i S) (value v i T) (value v i {q,l})
  have fr := Face.of_full s.nn pr
  have fs := Face.of_full s.nn ps
  have ft := Face.of_full s.nn pt
  have fz := Face.of_full s.nn pz
  rcases eq with rfl|rfl|rfl|rfl
  · exact s.take_pick ⟨fr,fs,ft,fz⟩ kS kT (fun α a b _ => jr α a b)
  · exact s.cycle.take ⟨fs,ft,fr,fz⟩ (s.pair_play kT jR (Or.inl (ot.ban s.srcJ s.kj.symm)))
  · exact s.tail.swap.tail.take ⟨ft,fs,fr,fz⟩ (s.pair_play kS jR (Or.inl (os.ban s.srcJ s.kj.symm)))
  · exact s.keep ⟨fr,fs,ft,fz⟩

theorem doubleP (nr : Novel B ρ i R) (ns : Novel B ρ i S) (nt : Novel B ρ i T)
    (or' : Only v ρ B k R) (os : Only v ρ B j S) (ot : Only v ρ B j T)
    (ir : ∀ α, value v i S ≤ α → value v i T ≤ α → Face v i α R) : False := by
  have kR := (s.bid nr).via s.clear or'
  have jS := (s.swap.bid ns).via s.clear os
  have jT := (s.tail.swap.bid nt).via s.clear ot
  obtain ⟨α,ps,pt,pz,eq⟩ := winner3 (value v i S) (value v i T) (value v i {q,l})
  have fr := ir _ ps pt
  have fs := Face.of_full s.nn ps
  have ft := Face.of_full s.nn pt
  have fz := Face.of_full s.nn pz
  rcases eq with rfl|rfl|rfl
  · exact s.swap.take ⟨fs,fr,ft,fz⟩ (s.pair_play kR jT (Or.inl (or'.ban s.srcJ s.kj.symm)))
  · exact s.tail.swap.take ⟨ft,fr,fs,fz⟩ (s.pair_play kR jS (Or.inl (or'.ban s.srcJ s.kj.symm)))
  · exact s.keep ⟨fr,fs,ft,fz⟩

end Load


namespace Twin
variable (s : Twin v C h ρ B c d p i k j)
include s


theorem block (lC : l ∈ C) (lh : l ≠ h)
    (cr : Covered v ρ B h i R) (cs : Covered v ρ B h i S) (ct : Covered v ρ B h i T)
    (bal : ∀ g, mark R g + mark S g + mark T g + bit l g =
      mark (B i) g + mark (B k) g + mark (B j) g + bit c g + bit d g)
    (deny : ∀ r q, Load v C h ρ B c d p i k j r q l R S T → False) :
    Blocked v (rows ρ i) B k j R S T := by
  intro r rd rk rj sale
  obtain ⟨q,_,rq⟩ := s.bare rd rk rj
  apply deny r q
  refine ⟨s,rd,rk,rj,rq,lC,lh,cr,cs,ct,bal,?_⟩
  simpa [rq,v_one] using sale


end Twin
end EFXNPlusFive.Homogeneous.Broad
