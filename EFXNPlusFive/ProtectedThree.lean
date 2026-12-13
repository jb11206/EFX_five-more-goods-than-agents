import EFXNPlusFive.ProtectedMoves

/-! Simultaneous discharge of three source paths. Pairwise separation need
not admit a common order: cyclic exclusions are allowed. -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous
open Finset PaidFour Quartet
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P D : Finset I} {B : I → Finset G}
  {h c d x y : G} {ρ i j r t : I} {p : I → ℕ}


variable {a b u : I} {q z : G} {R T : Finset G}


variable {w : I}

def Separated (R : I → I → Prop) (a t b u : I) : Prop :=
  ¬Walk R b t ∨ ¬Walk R a u

section Routes
variable {E : I → I → Prop} {σ τ : Equiv.Perm I}

theorem Separated.flip (sep : Separated E a t b u) : Separated E b u a t := sep.symm

theorem Separated.miss (sep : Separated E a t b u)
    (ai : Walk E a i) (it : Walk E i t) (p : Route E b u σ) : σ i = i := by
  by_contra ne
  obtain ⟨bi,iu⟩ := p.along i ne
  rcases sep with h|h
  · exact h (bi.trans it)
  · exact h (ai.trans iu)

theorem Separated.start (sep : Separated E a t b u)
    (at' : Walk E a t) (bu : Walk E b u) : a ≠ b := by
  intro eq
  subst b
  rcases sep with h|h
  · exact h at'
  · exact h bu

theorem Separated.follow (sep : Separated E a t b u) (p : Route E a t σ)
    (q : Route E b u τ) (m : σ i ≠ i) : τ (σ i) = σ i := by
  have m' : σ (σ i) ≠ σ i := fun he => m (σ.injective he)
  exact sep.miss (p.along _ m').1 (p.along _ m').2 q

theorem join3 (clr : Clear E)
    (at' : Walk E a t) (bu : Walk E b u) (rw' : Walk E r w)
    (sab : Separated E a t b u) (sar : Separated E a t r w) (sbr : Separated E b u r w) :
    ∃ σ : Equiv.Perm I, σ t = a ∧ σ u = b ∧ σ w = r ∧
      ∀ i, i ≠ t → i ≠ u → i ≠ w → σ i = i ∨ E i (σ i) := by
  obtain ⟨p,ap⟩ := route clr at'
  obtain ⟨q,bq⟩ := route clr bu
  obtain ⟨l,rl⟩ := route clr rw'
  let σ := (p.trans q).trans l
  have comp (i : I) : σ i = l (q (p i)) := rfl
  refine ⟨σ,?_,?_,?_,?_⟩
  · rw [comp,ap.endslot,sab.miss .refl at' bq,sar.miss .refl at' rl]
  · rw [comp,sab.flip.miss bu .refl ap,bq.endslot,sbr.miss .refl bu rl]
  · rw [comp,sar.flip.miss rw' .refl ap,sbr.flip.miss rw' .refl bq,rl.endslot]
  · intro i it iu iw
    rw [comp]
    by_cases ip : p i = i
    · rw [ip]
      by_cases iq : q i = i
      · rw [iq]; exact rl.loose _ iw
      · rw [sbr.follow bq rl iq]; exact bq.loose _ iu
    · rw [sab.follow ap bq ip,sar.follow ap rl ip]; exact ap.loose _ it

end Routes

theorem Deck.fill3 (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clr : Clear (Edge v ρ B))
    (an : a ≠ ρ) (bn : b ≠ ρ) (rn : r ≠ ρ)
    (tn : t ≠ ρ) (un : u ≠ ρ) (wn : w ≠ ρ)
    (at' : Walk (Edge v ρ B) a t) (bu : Walk (Edge v ρ B) b u) (rw' : Walk (Edge v ρ B) r w)
    (sab : Separated (Edge v ρ B) a t b u) (sar : Separated (Edge v ρ B) a t r w)
    (sbr : Separated (Edge v ρ B) b u r w)
    {R P Q Y : Finset G} (hr : v ρ h ≤ value v ρ R)
    (wp : value v t (B t) ≤ value v t P) (wq : value v u (B u) ≤ value v u Q)
    (wy : value v w (B w) ≤ value v w Y)
    (balance : ∀ x, mark R x + mark P x + mark Q x + mark Y x =
      bit h x + mark (B a) x + mark (B b) x + mark (B r) x + bit c x + bit d x)
    (headR : Safe v (cost v ρ B R) R) (headP : Safe v (cost v ρ B R) P)
    (headQ : Safe v (cost v ρ B R) Q) (headY : Safe v (cost v ρ B R) Y) :
    ∃ A : OwnerMap I G, IsEFX v A := by
  obtain ⟨σ,pt,pu,pw,step⟩ := join3 clr at' bu rw' sab sar sbr
  have fix := (step ρ tn.symm un.symm wn.symm).resolve_right (fun e => e.1 rfl)
  have ab := sab.start at' bu
  have ar := sar.start at' rw'
  have br := sbr.start bu rw'
  let L := Function.update B a P
  let J := Function.update L b Q
  let M := Function.update J r Y
  let T := Function.update M ρ R
  apply enact ρ B T σ R
  · intro x
    have c₁ := count_up B a P x
    have c₂ := count_up L b Q x
    have c₃ := count_up J r Y x
    have c₄ := count_up M ρ R x
    change count L x + _ = _ at c₁
    change count J x + _ = _ at c₂
    change count M x + _ = _ at c₃
    change count T x + _ = _ at c₄
    have lb : L b = B b := by simp [L,ab.symm]
    have jr : J r = B r := by simp [J,L,br.symm,ar.symm]
    have mρ : M ρ = {h} := by simp [M,J,L,an.symm,bn.symm,rn.symm,s.fix]
    rw [lb] at c₂
    rw [jr] at c₃
    rw [mρ,mark_one] at c₄
    have := s.stock x
    have := balance x
    omega
  · intro i
    by_cases e : i = ρ
    · subst i; simp [cost,T,fix]
    have e' : σ i ≠ ρ := fun h' => e (σ.injective (h'.trans fix.symm))
    simp only [cost,ite_eq_right e,T,Function.update_of_ne e']
    by_cases it : i = t
    · subst i; simpa [M,J,L,pt,ab,ar] using wp
    by_cases iu : i = u
    · subst i; simpa [M,J,pu,br] using wq
    by_cases iw : i = w
    · subst i; simpa [M,pw] using wy
    have na : σ i ≠ a := fun h' => it (σ.injective (h'.trans pt.symm))
    have nb : σ i ≠ b := fun h' => iu (σ.injective (h'.trans pu.symm))
    have nr : σ i ≠ r := fun h' => iw (σ.injective (h'.trans pw.symm))
    simpa [M,J,L,na,nb,nr] using noLoss (step i it iu iw)
  · intro i
    by_cases e : i = ρ
    · subst i; simpa [T] using headR
    by_cases ia : i = a
    · subst i; simpa [T,M,J,L,an,ab,ar] using headP
    by_cases ib : i = b
    · subst i; simpa [T,M,J,bn,br] using headQ
    by_cases ir : i = r
    · subst i; simpa [T,M,rn] using headY
    simpa [T,M,J,L,e,ia,ib,ir] using s.safe_packet nn hr (s.form i e)

theorem Deck.trial3 (s : Deck v C h ρ B c d) (clr : Clear (Edge v ρ B))
    (_an : a ≠ ρ) (_bn : b ≠ ρ) (_rn : r ≠ ρ)
    (tn : t ≠ ρ) (un : u ≠ ρ) (wn : w ≠ ρ)
    (at' : Walk (Edge v ρ B) a t) (bu : Walk (Edge v ρ B) b u) (rw' : Walk (Edge v ρ B) r w)
    (sab : Separated (Edge v ρ B) a t b u) (sar : Separated (Edge v ρ B) a t r w)
    (sbr : Separated (Edge v ρ B) b u r w)
    {Y Z J : Finset G} {e f : G} (ec : e ∈ C) (fc : f ∈ C) (ef : e ≠ f)
    (py : Packet C Y) (pz : Packet C Z) (pj : Packet C J)
    (pay : ∀ g ∈ C, v t g ≤ value v t Y)
    (paz : ∀ g ∈ C, v u g ≤ value v u Z)
    (paj : ∀ g ∈ C, v w g ≤ value v w J)
    (bal : ∀ x, mark Y x + mark Z x + mark J x + bit e x + bit f x =
      mark (B a) x + mark (B b) x + mark (B r) x + bit c x + bit d x) :
    ∃ A, Deck v C h ρ A e f ∧ A t = Y ∧ A u = Z ∧ A w = J ∧
      (∀ i, i ≠ t → i ≠ u → i ≠ w → value v i (B i) ≤ value v i (A i)) ∧
      (∀ i, i ≠ t → i ≠ u → i ≠ w → A i ≠ B i → value v i (B i) < value v i (A i)) ∧
      (a ≠ t → a ≠ u → a ≠ w → value v a (B a) < value v a (A a)) ∧
      (b ≠ t → b ≠ u → b ≠ w → value v b (B b) < value v b (A b)) ∧
      (r ≠ t → r ≠ u → r ≠ w → value v r (B r) < value v r (A r)) := by
  obtain ⟨σ,sta,sub,swr,step⟩ := join3 clr at' bu rw' sab sar sbr
  have fix := (step ρ tn.symm un.symm wn.symm).resolve_right (fun e => e.1 rfl)
  have ab := sab.start at' bu
  have ar := sar.start at' rw'
  have br := sbr.start bu rw'
  let L := Function.update B a Y
  let M := Function.update L b Z
  let N := Function.update M r J
  let A := N ∘ σ
  have ay : A t = Y := by simp [A,N,M,L,sta,ab,ar]
  have az : A u = Z := by simp [A,N,M,sub,br]
  have aj : A w = J := by simp [A,N,swr]
  have other (i : I) (it : i ≠ t) (iu : i ≠ u) (iw : i ≠ w) : A i = B (σ i) := by
    have ia : σ i ≠ a := fun he => it (σ.injective (he.trans sta.symm))
    have ib : σ i ≠ b := fun he => iu (σ.injective (he.trans sub.symm))
    have ir : σ i ≠ r := fun he => iw (σ.injective (he.trans swr.symm))
    simp [A,N,M,L,ia,ib,ir]
  have loss (i : I) (it : i ≠ t) (iu : i ≠ u) (iw : i ≠ w) : value v i (B i) ≤ value v i (A i) := by
    rw [other i it iu iw]; exact noLoss (step _ it iu iw)
  refine ⟨A,⟨s.peak,by rw [other _ tn.symm un.symm wn.symm,fix,s.fix],ec,fc,ef,?_,?_,?_⟩,
    ay,az,aj,loss,?_,?_,?_,?_⟩
  · intro i g hg
    by_cases it : i = t
    · rw [it,ay]; exact pay _ hg
    by_cases iu : i = u
    · rw [iu,az]; exact paz _ hg
    by_cases iw : i = w
    · rw [iw,aj]; exact paj _ hg
    exact (s.paid _ _ hg).trans (loss _ it iu iw)
  · intro x
    have z := count_up B a Y x
    have zz := count_up L b Z x
    have zzz := count_up M r J x
    rw [show L b = B b from Function.update_of_ne ab.symm _ _] at zz
    rw [show M r = B r by simp [M,L,ar.symm,br.symm]] at zzz
    have := s.stock x
    have := bal x
    rw [show count A x = count N x from count_perm N σ x]
    change count L x + _ = _ at z
    change count M x + _ = _ at zz
    change count N x + _ = _ at zzz
    omega
  · intro i ir
    by_cases it : i = t
    · rw [it,ay]; exact py
    by_cases iu : i = u
    · rw [iu,az]; exact pz
    by_cases iw : i = w
    · rw [iw,aj]; exact pj
    rw [other i it iu iw]
    exact s.form _ (fun e => ir (σ.injective (e.trans fix.symm)))
  · intro i it iu iw ch
    rw [other i it iu iw] at ch ⊢
    exact ((step _ it iu iw).resolve_left (fun he => ch (congrArg B he))).2.2
  · intro it iu iw
    rw [other _ it iu iw]
    exact ((step _ it iu iw).resolve_left
      (fun he => it (σ.injective (he.trans sta.symm)))).2.2
  · intro it iu iw
    rw [other _ it iu iw]
    exact ((step _ it iu iw).resolve_left
      (fun he => iu (σ.injective (he.trans sub.symm)))).2.2
  · intro it iu iw
    rw [other _ it iu iw]
    exact ((step _ it iu iw).resolve_left
      (fun he => iw (σ.injective (he.trans swr.symm)))).2.2

end
#print axioms join3
#print axioms Deck.fill3
#print axioms Deck.trial3
end EFXNPlusFive.Homogeneous

