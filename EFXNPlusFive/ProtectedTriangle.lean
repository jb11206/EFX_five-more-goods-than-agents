import EFXNPlusFive.ProtectedGood

/-! The first priced triangle exclusion: an actual paired-origin mixed
claimant cannot be a paired holder. This only uses two companion
requests in opposite colours and their real paths. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ a b j t : I} {B : I → Finset G}
  {h c d x : G} {p : I → ℕ}

/-- A claimant at its supplying source cannot occur in a live
two-colour triangle: its old unoffered arm replaces the requested
spare while the other two real paths take opposite-colour tickets. -/
theorem triangle_request_not_origin (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (ha : PairSource v ρ B a) (hb : PairSource v ρ B b) (hj : PairSource v ρ B j)
    (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    (req : Request v B c x b a)
    (bEdge : Mixed v ρ B d b j) (jEdge : Mixed v ρ B c j a) : False := by
  obtain ⟨_,_,u,k,kn,bk,hum,kwin⟩ := bEdge
  obtain ⟨_,_,e,r,rn,jr,hem,rwin⟩ := jEdge
  obtain ⟨y,xy,eb⟩ := named_pair hb req.1
  obtain ⟨w,ew,ea⟩ := named_pair ha hem
  obtain ⟨f,uf,ej⟩ := named_pair hj hum
  obtain ⟨xc,yc,_,_,xnc,_,_,_⟩ := s.pair_info hb.1 eb xy
  obtain ⟨ec,wc,_,_,enc,_,_,_⟩ := s.pair_info ha.1 ea ew
  obtain ⟨uc,fc,_,_,_,_,und,_⟩ := s.pair_info hj.1 ej uf
  have xw := s.no_cross ab.symm (show x ∈ B b by simp [eb]) (show w ∈ B a by simp [ea])
  have yf := s.no_cross bj (show y ∈ B b by simp [eb]) (show f ∈ B j by simp [ej])
  have aw : value v a (B a) < value v a {x,w} := by
    have hc := o.arm_pad s ha.1 ea ew
    have hreq := req.2
    rw [v_two v a xnc] at hreq
    rw [v_two v a xw]
    exact hreq.trans_le (add_le_add le_rfl hc)
  have noBa : ¬ Walk (Edge v ρ B) b a := fun w' => ab (source_only ha.2.1 w').symm
  have noJa : ¬ Walk (Edge v ρ B) j a := fun w' => aj (source_only ha.2.1 w').symm
  have noJk := o.no_self s.flip hj.1 kn ej uf kwin
  obtain ⟨A,ok,ha',hk',hr',weak,_⟩ := s.trial3 (o.clear s)
    ha.1 hb.1 hj.1 ha.1 kn rn (show Walk (Edge v ρ B) a a from .refl) bk jr
    (Or.inl noBa) (Or.inl noJa) (Or.inl noJk)
    yc fc yf (packet_pair xc wc xw) (packet_pair uc s.pd und) (packet_pair ec s.pc enc)
    (fun q hq => (s.paid a q hq).trans aw.le)
    (fun q hq => (s.paid k q hq).trans kwin.le)
    (fun q hq => (s.paid r q hq).trans rwin.le)
    (fun q => by
      rw [ea,eb,ej,mark_two ew,mark_two xy,mark_two uf,mark_two xw,mark_two und,mark_two enc]
      omega)
  refine o.pareto ok ?_ ⟨a,by simpa [ha'] using aw⟩
  intro i
  by_cases hi : i = a
  · subst i; simpa [ha'] using aw.le
  by_cases hk : i = k
  · subst i; simpa [hk'] using kwin.le
  by_cases he : i = r
  · subst i; simpa [hr'] using rwin.le
  exact weak i hi hk he

theorem three_charged_rows (s : Deck v C h ρ B c d) (hc : C.card = 9)
    (ha : PairSource v ρ B a) (hb : PairSource v ρ B b) (hj : PairSource v ρ B j)
    (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j) :
    chargedRows C B = {a,b,j,ρ} := by
  have hρ : ρ ∈ chargedRows C B :=
    mem_chargedRows.mpr (by rw [s.fix]; exact singleton_subset_iff.mpr s.peak.1)
  have hmem (i : I) (hi : PairSource v ρ B i) : i ∈ chargedRows C B := by
    apply mem_chargedRows.mpr
    rcases s.form i hi.1 with ⟨q,_,hq⟩ | hpair
    · have he := hi.2.2
      rw [hq,card_singleton] at he
      omega
    · exact hpair.2
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (hmem a ha) (insert_subset (hmem b hb)
      (insert_subset (hmem j hj) (singleton_subset_iff.mpr hρ)))
  · have hrows := (s.reserve hc).four
    rw [hrows]
    simp [ab,aj,bj,ha.1,hb.1,hj.1]

/-- The actual mixed claimant at a live triangle is bare. This removes
a real physical case; excluding low buyers and settling the resulting
triangle are separate. -/
theorem triangle_buyer_bare (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (hc : C.card = 9)
    (ha : PairSource v ρ B a) (hb : PairSource v ρ B b) (hj : PairSource v ρ B j)
    (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    (tn : t ≠ ρ) (path : Walk (Edge v ρ B) a t) (req : Request v B c x b t)
    (bEdge : Mixed v ρ B d b j) (jEdge : Mixed v ρ B c j a) :
    ∃ q, q ∉ C ∧ B t = {q} := by
  rcases s.form t tn with h | hp
  · exact h
  have ht : t ∈ chargedRows C B := mem_chargedRows.mpr hp.2
  rw [three_charged_rows s hc ha hb hj ab aj bj,mem_insert,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with h | h | h | h
  · subst t
    exact (triangle_request_not_origin s o ha hb hj ab aj bj req bEdge jEdge).elim
  · subst t; exact (ab (source_only hb.2.1 path)).elim
  · subst t; exact (aj (source_only hj.2.1 path)).elim
  · exact (tn h).elim

#print axioms triangle_buyer_bare
end EFXNPlusFive.Homogeneous.ProtectedStop
