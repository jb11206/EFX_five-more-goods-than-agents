import EFXNPlusFive.ProtectedRounds
import EFXNPlusFive.ProtectedGood

/-! Paying the physical heads when an endpoint may take less than its
old packet, and the quiet side of the six-active-label argument. -/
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


/-- A single terminal may give up its old price. It must buy every
active atom and every actual reserve head; its own heads cost no more
than its receipt. All other payments are at the original deck prices. -/
theorem Deck.final1 (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clr : Clear (Edge v ρ B)) (an : a ≠ ρ) (tn : t ≠ ρ)
    (path : Walk (Edge v ρ B) a t)
    {R Y : Finset G} (hr : v ρ h ≤ value v ρ R)
    (pay : ∀ g ∈ C, v t g ≤ value v t Y)
    (balance : ∀ x, mark R x + mark Y x = bit h x + mark (B a) x + bit c x + bit d x)
    (headR : Safe v (cost v ρ B R) R) (headY : Safe v (cost v ρ B R) Y)
    (against : ∀ g ∈ R, value v t (R.erase g) ≤ value v t Y) :
    ∃ A : OwnerMap I G, IsEFX v A := by
  obtain ⟨σ,hσ⟩ := route clr path
  have fix := (hσ.loose ρ tn.symm).resolve_right (fun e => e.1 rfl)
  let L := Function.update B a Y
  let J := Function.update L ρ R
  have jt : J (σ t) = Y := by simp [J,L,hσ.endslot,an]
  have jr : J (σ ρ) = R := by simp [J,fix]
  have other (i : I) (it : i ≠ t) : cost v ρ B R i ≤ value v i (J (σ i)) := by
    by_cases ir : i = ρ
    · rw [ir,jr]; simp [cost]
    have sr : σ i ≠ ρ := fun e => ir (σ.injective (e.trans fix.symm))
    have sa : σ i ≠ a := fun e => it (σ.injective (e.trans hσ.endslot.symm))
    simpa [cost,J,L,ir,sr,sa] using noLoss (hσ.loose i it)
  apply Quartet.finish v (J ∘ σ)
  · intro x
    rw [count_perm]
    have z := count_up B a Y x
    have z' := count_up L ρ R x
    change count L x + _ = _ at z
    change count J x + _ = _ at z'
    rw [show L ρ = {h} by simp [L,an.symm,s.fix],mark_one] at z'
    have := s.stock x
    have := balance x
    omega
  · intro i j g gj
    change g ∈ J (σ j) at gj
    change value v i ((J (σ j)).erase g) ≤ value v i (J (σ i))
    by_cases it : i = t
    · subst i; rw [jt]
      by_cases jr' : σ j = ρ
      · simp [jr',J] at gj ⊢; exact against g gj
      by_cases ja : σ j = a
      · simp [ja,J,L,an] at gj ⊢; exact v_mono v nn t (erase_subset _ _)
      rw [show J (σ j) = B (σ j) by simp [J,L,jr',ja]] at gj ⊢
      rcases s.form _ jr' with ⟨q,_,hq⟩|⟨two,sub⟩
      · rw [hq,mem_singleton] at gj
        rw [hq,gj,erase_singleton]
        simpa [value] using (nn t h).trans (pay h s.peak.1)
      · have one : ((B (σ j)).erase g).card = 1 := by rw [card_erase_of_mem gj,two]
        obtain ⟨x,hx⟩ := card_eq_one.mp one
        have xj := mem_of_mem_erase (show x ∈ (B (σ j)).erase g by rw [hx]; simp)
        rw [hx,v_one]
        exact pay x (sub xj)
    · apply le_trans _ (other _ it)
      have safe (k : I) : Safe v (cost v ρ B R) (J k) := by
        by_cases kr : k = ρ
        · simpa [J,kr] using headR
        by_cases ka : k = a
        · simpa [J,L,ka,an] using headY
        simpa [J,L,ka,kr] using s.safe_packet nn hr (s.form _ kr)
      exact safe _ _ _ gj

def Quiet (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (a : I) (c : G) :=
  ∀ l ∈ B a, ∀ i, i ≠ ρ → value v i {l,c} ≤ value v i (B i)

namespace Round
variable (s : Round v C D h ρ M U b a t B c d x y p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
include s nn no

theorem quiet_cost (ea : B a = {l,m}) (lm : l ≠ m)
    (quiet : Quiet v ρ B a c) :
    value v ρ {h,d} < value v ρ (B a) ∧ value v ρ {h,c} < value v ρ (B a) := by
  obtain ⟨lc,mc,_,_,ln,mn,ld,md⟩ := s.deck.pair_info s.an ea lm
  have c_append (cd : v ρ c ≤ v ρ d) : value v ρ {h,d} < value v ρ (B a) := by
    by_contra! cheap
    have hr : v ρ h ≤ value v ρ {h,d} := in_packet nn _ (by simp)
    have paid (i : I) (ir : i ≠ ρ) : value v i {l,m} ≤ value v i (B i) :=
      by simpa [ea] using source_pays s.srcA s.an i ir
    apply no
    refine s.deck.fill1 nn s.clear s.an s.an .refl hr (P:={l,m,c}) ?_ ?_
      (s.deck.safe_pair hr s.deck.peak.1 s.deck.pd s.deck.flip.ch.symm)
      (safe_three lm ln mn (lift_cost (by rwa [← ea]) paid) (lift_cost ?_ ?_) (lift_cost ?_ ?_))
    · rw [ea]; exact v_mono v nn a (by simp)
    · intro g
      rw [ea,mark_two lm,mark_two s.deck.flip.ch.symm,mark_three lm ln mn]; omega
    · rw [v_two _ _ ln,v_two _ _ s.deck.flip.ch.symm]
      exact add_le_add (s.deck.peak.2 _ lc) cd
    · exact quiet l (by simp [ea])
    · rw [v_two _ _ mn,v_two _ _ s.deck.flip.ch.symm]
      exact add_le_add (s.deck.peak.2 _ mc) cd
    · exact quiet m (by simp [ea])
  have d_append (dc : v ρ d ≤ v ρ c) : value v ρ {h,c} < value v ρ (B a) := by
    obtain ⟨g,gm,over⟩ := s.stop.quiet_cost s.cut s.deck s.opt nn no ea lm
    simp only [mem_insert,mem_singleton] at gm
    rcases gm with gl|gm|gd
    · rw [gl,erase_insert (by simp [lm,ld]),v_two _ _ md,v_two _ _ s.deck.ch.symm] at over
      exact (over.not_ge (add_le_add (s.deck.peak.2 _ mc) dc)).elim
    · rw [gm,erase_insert_of_ne lm,erase_insert (by simp [md]),v_two _ _ ld,
        v_two _ _ s.deck.ch.symm] at over
      exact (over.not_ge (add_le_add (s.deck.peak.2 _ lc) dc)).elim
    · simpa [gd,erase_insert_of_ne ld,erase_insert_of_ne md,ea] using over
  rcases le_total (v ρ c) (v ρ d) with cd|dc
  · have hd := c_append cd
    refine ⟨hd,lt_of_le_of_lt ?_ hd⟩
    rw [v_two _ _ s.deck.ch.symm,v_two _ _ s.deck.flip.ch.symm]
    exact add_le_add_right cd _
  · have hc := d_append dc
    refine ⟨lt_of_le_of_lt ?_ hc,hc⟩
    rw [v_two _ _ s.deck.ch.symm,v_two _ _ s.deck.flip.ch.symm]
    exact add_le_add_right dc _

theorem quiet_arm (ea : B a = {l,m}) (lm : l ≠ m) (quiet : Quiet v ρ B a c) :
    v ρ c < v ρ l ∧ v ρ d < v ρ l := by
  obtain ⟨_,mc,_⟩ := s.deck.pair_info s.an ea lm
  have mh := s.deck.peak.2 _ mc
  obtain ⟨hd,hc⟩ := s.quiet_cost nn no ea lm quiet
  rw [ea,v_two _ _ lm,v_two _ _ s.deck.ch.symm] at hc
  rw [ea,v_two _ _ lm,v_two _ _ s.deck.flip.ch.symm] at hd
  constructor <;> linarith

theorem quiet_exclude (all : Rounds v C D h ρ M U)
    (quiet : Quiet v ρ B a c) (ea : B a = {l,m}) (lm : l ≠ m)
    (im : i ∈ M) (ib : i ≠ b) (top : Top v C i g) :
    g ∉ ({m,c,d} : Finset G) := by
  intro gm
  obtain ⟨lc,mc,lh,_,_,mn,_,md⟩ := s.deck.pair_info s.an ea lm
  obtain ⟨cl,dl⟩ := s.quiet_arm nn no ea lm quiet
  have hr : v ρ h ≤ value v ρ {h,l} := in_packet nn _ (by simp)
  have cover (z : G) (zc : z ∈ C) : v i z ≤ value v i {m,c,d} :=
    (top.2 z zc).trans (in_packet nn _ gm)
  have rc : value v ρ {m,c} ≤ value v ρ {h,l} := by
    rw [v_two _ _ mn,v_two _ _ lh.symm]
    exact add_le_add (s.deck.peak.2 _ mc) cl.le
  have rd : value v ρ {m,d} ≤ value v ρ {h,l} := by
    rw [v_two _ _ md,v_two _ _ lh.symm]
    exact add_le_add (s.deck.peak.2 _ mc) dl.le
  have rp : value v ρ {c,d} ≤ value v ρ {h,l} := by
    rw [v_two _ _ s.deck.cd,v_two _ _ lh.symm]
    exact add_le_add (s.deck.peak.2 _ s.deck.pc) dl.le
  have ma : m ∈ B a := by simp [ea]
  apply no
  refine s.deck.final1 nn s.clear s.an (s.ordinary im) (s.reach_mobile nn no all im ib)
    hr cover ?_ (s.deck.safe_pair hr s.deck.peak.1 lc lh.symm)
    (safe_three mn md s.deck.cd (lift_cost rc (quiet _ ma))
      (lift_cost rd (fun j jr => s.quiet_d nn no ma jr))
      (lift_cost rp (s.opt.pads s.deck nn no))) ?_
  · intro w
    rw [ea,mark_two lm,mark_two lh.symm,mark_three mn md s.deck.cd]
    omega
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with he|he <;> subst z
    · simpa [lh.symm] using cover l lc
    · simpa [erase_insert_of_ne lh.symm] using cover h s.deck.peak.1

/-- In the quiet case every other mobile top is in the first pair. -/
theorem quiet_top (all : Rounds v C D h ρ M U) (quiet : Quiet v ρ B a c)
    (im : i ∈ M) (ib : i ≠ b) (top : Top v C i g)
    (pool : g ∈ SixPool C M U) : g ∈ B b := by
  by_contra ng
  obtain ⟨l,m,lm,ea⟩ := card_eq_two.mp s.ab_two
  have in' := (s.six_minus g).mp (mem_sdiff.mpr ⟨pool,ng⟩)
  rw [ea,mem_insert,mem_singleton] at in'
  rcases in' with (gl|gm)|gc|gd
  · apply s.quiet_exclude nn no all quiet (show B a = {m,l} by rw [ea,pair_comm])
      lm.symm im ib top
    simp [gl]
  · exact s.quiet_exclude nn no all quiet ea lm im ib top (by simp [gm])
  · exact s.quiet_exclude nn no all quiet ea lm im ib top (by simp [gc])
  · exact s.quiet_exclude nn no all quiet ea lm im ib top (by simp [gd])

end Round
end
#print axioms Deck.final1
#print axioms Round.quiet_cost
#print axioms Round.quiet_top
end EFXNPlusFive.Homogeneous

