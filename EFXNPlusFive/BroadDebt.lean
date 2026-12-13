import EFXNPlusFive.BroadSheet

/-! Every admitted pure debt has the same reserve price, entry
restriction and old-price head bank, including an offer with only one
available colour. -/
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

/-- A pure triple that can be made the residual article of a pair of
opposite-colour mixed paths. Its old-price origin need not be unique. -/
structure Certified (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (h : G)
    (i k j : I) (T : Finset G) : Prop where
  covered : Covered v ρ B h i T
  cheap : value v ρ T < v ρ h
  predecessor : ∀ t, Walk (Edge v ρ B) i t → value v t T < v t h
  sources : ∀ r, r ≠ ρ → Source v ρ B r → Via v ρ B r T → r = k ∨ r = j
  paths : ∀ t, Demand v ρ B T t → Walk (Edge v ρ B) k t ∨ Walk (Edge v ρ B) j t

theorem certify (s : BroadFrame v C h ρ B c d p i k j u b x y f z)
    (dt : Debt v C ρ B h x y b z l T) : Certified v ρ B h i k j T := by
  refine ⟨⟨dt.paid,dt.cap,fun g _ => (v_mono _ s.nn _ (erase_subset g _)).trans
    (s.low_debt dt).le⟩,s.reserve dt,fun _ path => s.cone dt path,?_,
    fun _ dem => s.origins dt dem.1 dem.2.le⟩
  rintro r rn src ⟨t,⟨_,win⟩,rt⟩
  rcases s.deck.form _ rn with ⟨q,qc,br⟩ | pair
  · exact (s.no_bare dt rn src br qc rt win.le).elim
  rcases s.roots (show PairSource v ρ B r from ⟨rn,src,pair.1⟩) with rfl|rk|rj
  · exact ((s.cone dt rt).not_ge ((s.deck.paid _ _ s.deck.peak.1).trans win.le)).elim
  · exact Or.inl rk
  · exact Or.inr rj

theorem Certified.low (dt : Certified v ρ B h i k j T) : value v i T < v i h :=
  dt.predecessor _ .refl

theorem Certified.no_predecessor (dt : Certified v ρ B h i k j T)
    (deck : Deck v C h ρ B c d) : ¬Via v ρ B i T := by
  rintro ⟨t,⟨_,win⟩,path⟩
  exact (dt.predecessor _ path).not_ge ((deck.paid _ _ deck.peak.1).trans win.le)


namespace Sheet
variable (s : Sheet v C h ρ B c d p i k j u b x y f z)
include s

theorem T_if (win : Bid v ρ B {u,d}) : Certified v ρ B h i k j {x,y,b} := by
  obtain ⟨l,a,lv⟩ := s.rotate.offer
  obtain ⟨m,_,eq⟩ := named_pair s.srcJ lv.req.1
  have s' : BroadFrame v C h ρ B c d p i k j u b x y l m :=
    ⟨s.toCycleFrame,s.Xi,s.Xk,eq,s.highI,s.highK,s.highJ,s.gen,s.bk,s.oU win,⟨a,lv⟩⟩
  exact certify s' s'.debtT

theorem billT : Certified v ρ B h i k j {x,y,b} := by
  obtain ⟨a,an,r|r⟩ := s.ou
  · exact s.flip.T_if ⟨a,an,r.2⟩
  · exact s.T_if ⟨a,an,r.2⟩

theorem U_if (win : Bid v ρ B {f,c}) :
    Certified v ρ B h i k j {x,y,z} ∧
      ∀ t, Walk (Edge v ρ B) j t → value v t {x,y,z} < v t h := by
  obtain ⟨l,a,lu⟩ := s.rotate.rotate.flip.offer
  obtain ⟨m,_,eq⟩ := named_pair s.srcI lu.req.1
  have s' : BroadFrame v C h ρ B c d p i k j l m x y f z :=
    ⟨s.toCycleFrame,eq,s.Xk,s.Xj,s.highI,s.highK,s.highJ,s.gen,s.bk,⟨a,lu⟩,s.oV win⟩
  exact ⟨certify s' s'.debtU,fun _ => s'.j_U⟩

theorem U_entry :
    Certified v ρ B h i k j {x,y,z} ∧
      ∀ t, Walk (Edge v ρ B) j t → value v t {x,y,z} < v t h := by
  obtain ⟨a,an,r|r⟩ := s.ov
  · exact s.U_if ⟨a,an,r.2⟩
  · exact s.flip.U_if ⟨a,an,r.2⟩

theorem billU : Certified v ρ B h i k j {x,y,z} := s.U_entry.1

theorem onlyU : Only v ρ B k {x,y,z} := by
  intro r rn src via
  refine (s.billU.sources _ rn src via).resolve_right ?_
  rintro rfl
  obtain ⟨t,⟨_,win⟩,path⟩ := via
  exact (s.U_entry.2 _ path).not_ge ((s.deck.paid _ _ s.deck.peak.1).trans win.le)

theorem billS (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Certified v ρ B h i k j {x,b,z} :=
  certify (s.both up fk) (s.both up fk).debtS

theorem S_forbid_k (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c})
    (via : Via v ρ B k {x,b,z}) : ¬Bid v ρ B {y,c} := by
  obtain ⟨t,⟨_,win⟩,kt⟩ := via
  rintro ⟨a,an,wa⟩
  have ay := s.witness an (show ProtectedStop.Request v B c y k a from ⟨s.yk,wa⟩)
  exact ((s.both up fk).swap.k_N_if ay kt).not_ge
    ((s.deck.paid t h s.deck.peak.1).trans win.le)

theorem S_forbid_j (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c})
    (via : Via v ρ B j {x,b,z}) : ¬Bid v ρ B {y,d} := by
  obtain ⟨t,⟨_,win⟩,jt⟩ := via
  rintro ⟨a,an,wa⟩
  have ay := s.flip.witness an (show ProtectedStop.Request v B d y k a from ⟨s.yk,wa⟩)
  exact ((s.both up fk).swap.j_N_if ay jt).not_ge
    ((s.deck.paid t h s.deck.peak.1).trans win.le)

end Sheet
end EFXNPlusFive.Homogeneous.Broad
