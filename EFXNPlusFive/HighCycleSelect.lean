import EFXNPlusFive.HighCycleCross

/-! Selection of a safe pivot with three singly offered slots.
All strict claims are in the original whole-packet graph. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet
set_option linter.unusedSectionVars false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t a w : I} {B : I → Finset G}
  {h c d u b x y f z g : G} {p : I → ℕ}

namespace SingleStock
variable (s : SingleStock v C h ρ B c d p i k j u b x y f z)
include s

theorem forward_entry (fore : Wanted v ρ B {u,y}) :
    ∃ t, t ≠ ρ ∧ Walk (Edge v ρ B) i t ∧ value v t (B t) < value v t {u,y} ∧
      ¬Walk (Edge v ρ B) k t ∧ ¬Walk (Edge v ρ B) j t := by
  obtain ⟨t,tn,win⟩ := fore
  obtain ⟨r,rn,rs,rt⟩ := ordinary_origin s.clear tn
  rw [s.exclusive tn win rn rs rt] at rt
  exact ⟨t,tn,rt,win,fun w => s.ik (s.exclusive tn win s.knr s.srcK.2.1 w).symm,
    fun w => s.ij (s.exclusive tn win s.jnr s.srcJ.2.1 w).symm⟩

theorem not_all_forward (fi : Wanted v ρ B {u,y}) (fk : Wanted v ρ B {x,z})
    (fj : Wanted v ρ B {f,b}) : False := by
  obtain ⟨t,tn,it,wt,nkt,njt⟩ := s.forward_entry fi
  obtain ⟨a,an,ka,wa,nja,_⟩ := s.rotate.forward_entry fk
  obtain ⟨w,wn,jw,ww,_,_⟩ := s.rotate.rotate.forward_entry fj
  refine s.opt.ban3 s.deck s.inr s.knr s.jnr tn an wn it ka jw
    (Or.inl nkt) (Or.inl njt) (Or.inl nja) s.deck.pc s.deck.pd s.deck.cd
    (packet_pair s.uC s.yC s.uy) (packet_pair s.xC s.zC s.xz)
    (packet_pair s.fC s.bC s.bf.symm) wt wa ww ?_
  intro g
  rw [s.stock,mark_two s.uy,mark_two s.xz,mark_two s.bf.symm]
  omega

theorem back_pair (here : Via v ρ B i {u,z}) (next : Via v ρ B j {x,b}) : False := by
  obtain ⟨t,it,wt⟩ := here
  obtain ⟨a,ja,wa⟩ := next
  obtain ⟨w,e⟩ := s.V
  refine s.opt.ban3 s.deck s.inr s.knr s.jnr (walk_away it s.inr) e.tn
    (walk_away ja s.jnr) it e.path ja (Or.inr (e.avoids s.srcI s.ik))
    (Or.inr (s.back_miss wa)) (Or.inl (e.avoids s.srcJ s.kj.symm))
    s.yC s.deck.pd s.yd (packet_pair s.uC s.zC s.uz)
    (packet_pair s.fC s.deck.pc s.fc) (packet_pair s.xC s.bC s.bx.symm) wt e.req.2 wa ?_
  intro g
  rw [s.stock,mark_two s.uz,mark_two s.fc,mark_two s.bx.symm]
  omega

theorem back_own (di : Via v ρ B i {u,z}) (dk : Via v ρ B k {x,b})
    (dj : Via v ρ B j {f,y}) : False := by
  obtain ⟨t,it,wt⟩ := di
  obtain ⟨a,ka,wa⟩ := dk
  obtain ⟨w,jw,ww⟩ := dj
  refine s.opt.ban3 s.deck s.inr s.knr s.jnr (walk_away it s.inr)
    (walk_away ka s.knr) (walk_away jw s.jnr) it ka jw
    (Or.inr (s.back_miss wa)) (Or.inl (s.rotate.rotate.back_miss wt))
    (Or.inr (s.rotate.back_miss ww)) s.deck.pc s.deck.pd s.deck.cd
    (packet_pair s.uC s.zC s.uz) (packet_pair s.xC s.bC s.bx.symm)
    (packet_pair s.fC s.yC s.yf.symm) wt wa ww ?_
  intro g
  rw [s.stock,mark_two s.uz,mark_two s.bx.symm,mark_two s.yf.symm]
  omega

theorem back_next (di : Via v ρ B k {u,z}) (dk : Via v ρ B j {x,b})
    (dj : Via v ρ B i {f,y}) : False := by
  obtain ⟨t,kt,wt⟩ := di
  obtain ⟨a,ja,wa⟩ := dk
  obtain ⟨w,iw,ww⟩ := dj
  refine s.opt.ban3 s.deck s.inr s.knr s.jnr (walk_away iw s.inr)
    (walk_away kt s.knr) (walk_away ja s.jnr) iw kt ja
    (Or.inl (s.rotate.back_miss ww)) (Or.inr (s.back_miss wa))
    (Or.inl (s.rotate.rotate.back_miss wt)) s.deck.pc s.deck.pd s.deck.cd
    (packet_pair s.fC s.yC s.yf.symm) (packet_pair s.uC s.zC s.uz)
    (packet_pair s.xC s.bC s.bx.symm) ww wt wa ?_
  intro g
  rw [s.stock,mark_two s.yf.symm,mark_two s.uz,mark_two s.bx.symm]
  omega

/-- Bare origin excludes both uses of i and both other bare bids;
the two remaining entries would make a prohibited two-cycle. -/
theorem back_bare (bk : BareVia v C ρ B {x,b})
    (di : Wanted v ρ B {u,z}) (dj : Wanted v ρ B {f,y}) : False := by
  have first := s.bare_first bk
  have ne := s.bare_no_predecessor bk
  have pi : Via v ρ B k {u,z} := by
    rcases s.rotate.rotate.back_cases di with own | succ | bare
    · exact (ne.1 own).elim
    · exact succ
    · exact (lt_asymm first.2 (s.rotate.rotate.bare_first bare).1).elim
  have pj : Via v ρ B j {f,y} := by
    rcases s.rotate.back_cases dj with own | succ | bare
    · exact own
    · exact (ne.2 succ).elim
    · exact (lt_asymm first.1 (s.rotate.bare_first bare).2).elim
  exact s.rotate.rotate.back_pair pj pi

theorem not_all_back (di : Wanted v ρ B {u,z}) (dk : Wanted v ρ B {x,b})
    (dj : Wanted v ρ B {f,y}) : False := by
  have pi := (s.rotate.rotate.back_cases di)
  have pk := s.back_cases dk
  have pj := s.rotate.back_cases dj
  rcases pi with oi | ni | bi
  · rcases pk with ok | nk | bk
    · rcases pj with oj | nj | bj
      · exact s.back_own oi ok oj
      · exact s.rotate.back_pair ok nj
      · exact s.rotate.back_bare bj dk di
    · exact s.back_pair oi nk
    · exact s.back_bare bk di dj
  · rcases pj with oj | nj | bj
    · exact s.rotate.rotate.back_pair oj ni
    · rcases pk with ok | nk | bk
      · exact s.rotate.back_pair ok nj
      · exact s.back_next ni nk nj
      · exact s.back_bare bk di dj
    · exact s.rotate.back_bare bj dk di
  · exact s.rotate.rotate.back_bare bi dj dk

/-- Exact [1618] selection on the fixed deck. The output contains all
three possible physical orientations, not a renamed valuation table. -/
theorem selected :
    Single.Frame v C ρ B h c d p i k j u b x y f z ∨
    Single.Frame v C ρ B h c d p k j i x y f z u b ∨
    Single.Frame v C ρ B h c d p j i k f z u b x y := by
  by_cases dk : Wanted v ρ B {x,b}
  · have fi := fun a => s.reciprocal a dk
    by_cases di : Wanted v ρ B {u,z}
    · have fj := fun a => s.rotate.rotate.reciprocal a di
      exact Or.inr (Or.inl (s.rotate.safe (s.not_all_back di dk) fj))
    · exact Or.inr (Or.inr (s.rotate.rotate.safe di fi))
  · by_cases fk : Wanted v ρ B {x,z}
    · have dj := s.rotate.reciprocal fk
      by_cases fj : Wanted v ρ B {f,b}
      · exact Or.inr (Or.inr (s.rotate.rotate.safe (s.rotate.rotate.reciprocal fj)
          (fun fi => s.not_all_forward fi fk fj)))
      · exact Or.inr (Or.inl (s.rotate.safe dj fj))
    · exact Or.inl (s.safe dk fk)

end SingleStock
end EFXNPlusFive.Homogeneous.ProtectedStop
