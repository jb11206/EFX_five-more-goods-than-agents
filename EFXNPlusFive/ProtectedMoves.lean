import EFXNPlusFive.ProtectedSelector

/-!
# Reserve paths and complete physical payments

Each move consumes the *specified* former packet or packets and two
physical free atoms.  Price bounds concern deletion of every actual atom
and do not ignore zero-priced atoms.
-/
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

theorem Deck.apart (s : Deck v C h ρ B c d) (hi : x ∈ B i) : x ≠ c :=
  fun e => s.free i (e ▸ hi)

theorem Deck.occupied (s : Deck v C h ρ B c d) (hi : x ∈ B i) :
    x ≠ c ∧ x ≠ d := ⟨s.apart hi,s.flip.apart hi⟩

theorem Deck.budget (s : Deck v C h ρ B c d) (hr : v ρ h ≤ value v ρ R)
    (i : I) (g : G) (hg : g ∈ C) : v i g ≤ cost v ρ B R i := by
  by_cases hi : i = ρ
  · subst i; simpa [cost] using (s.peak.2 g hg).trans hr
  · simpa [cost,hi] using s.paid i g hg

theorem in_packet (nn : ∀ i g, 0 ≤ v i g) (i : I)
    (hm : x ∈ R) : v i x ≤ value v i R := by
  rw [← v_one v i x]
  exact v_mono v nn _ (singleton_subset_iff.mpr hm)

theorem Deck.safe_pair (s : Deck v C h ρ B c d) (hr : v ρ h ≤ value v ρ R)
    (hx : x ∈ C) (hy : y ∈ C) (xy : x ≠ y) : Safe v (cost v ρ B R) {x,y} :=
  safe_two xy (fun i => s.budget hr i x hx) (fun i => s.budget hr i y hy)

theorem Deck.safe_packet (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (hr : v ρ h ≤ value v ρ R) (pkt : Packet C T) : Safe v (cost v ρ B R) T := by
  rcases pkt with ⟨q,_,rfl⟩|⟨two,sub⟩
  · intro i g hg
    rw [mem_singleton] at hg
    subst g
    simpa [value] using (nn i h).trans (s.budget hr i h s.peak.1)
  · obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp two
    exact s.safe_pair hr (sub (by simp)) (sub (by simp)) xy

theorem packet_pair (hx : x ∈ C) (hy : y ∈ C) (xy : x ≠ y) : Packet C {x,y} :=
  Or.inr ⟨card_pair xy,insert_subset hx (singleton_subset_iff.mpr hy)⟩

theorem Deck.pair_info (s : Deck v C h ρ B c d) (ir : i ≠ ρ)
    (eq : B i = {x,y}) (xy : x ≠ y) :
    x ∈ C ∧ y ∈ C ∧ x ≠ h ∧ y ≠ h ∧ x ≠ c ∧ y ≠ c ∧ x ≠ d ∧ y ≠ d := by
  have xi : x ∈ B i := by simp [eq]
  have yi : y ∈ B i := by simp [eq]
  have sub : B i ⊆ C := by
    rcases s.form i ir with ⟨q,_,e⟩|pr
    · have ce := congrArg Finset.card eq
      rw [e,card_singleton,card_pair xy] at ce; contradiction
    · exact pr.2
  exact ⟨sub xi,sub yi,fun e => s.away ir (e ▸ xi),fun e => s.away ir (e ▸ yi),
    s.apart xi,s.apart yi,s.flip.apart xi,s.flip.apart yi⟩
theorem Deck.fill0 (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    {R : Finset G} (hr : v ρ h ≤ value v ρ R)
    (balance : ∀ x, mark R x = bit h x + bit c x + bit d x)
    (head : Safe v (cost v ρ B R) R) : ∃ a : OwnerMap I G, IsEFX v a := by
  let T := Function.update B ρ R
  apply enact ρ B T (Equiv.refl I) R
  · intro x
    have ch := count_up B ρ R x
    rw [s.fix,mark_one,balance] at ch
    change count T x + _ = _ at ch
    have := s.stock x
    omega
  · intro i
    by_cases e : i = ρ
    · subst i; simp [cost,T]
    · simp [cost,T,e]
  · intro j
    by_cases e : j = ρ
    · subst j; simpa [T] using head
    · simpa [T,e] using s.safe_packet nn hr (s.form _ e)

theorem Deck.fill1 (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g) (clr : Clear (Edge v ρ B))
    {a t : I} (an : a ≠ ρ) (tn : t ≠ ρ) (path : Walk (Edge v ρ B) a t)
    {R P : Finset G} (hr : v ρ h ≤ value v ρ R)
    (win : value v t (B t) ≤ value v t P)
    (balance : ∀ x, mark R x + mark P x = bit h x + mark (B a) x + bit c x + bit d x)
    (headR : Safe v (cost v ρ B R) R) (headP : Safe v (cost v ρ B R) P) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  obtain ⟨p,hp⟩ := route clr path
  have fix := (hp.loose ρ tn.symm).resolve_right (fun e => e.1 rfl)
  let L := Function.update B a P
  let T := Function.update L ρ R
  apply enact ρ B T p R
  · intro x
    have c₁ := count_up B a P x
    have c₂ := count_up L ρ R x
    change count L x + _ = _ at c₁
    change count T x + _ = _ at c₂
    have lρ : L ρ = {h} := by simp [L,an.symm,s.fix]
    rw [lρ,mark_one] at c₂
    have := s.stock x
    have := balance x
    omega
  · intro i
    by_cases e : i = ρ
    · subst i; simp [cost,T,fix]
    have e' : p i ≠ ρ := fun h => e (p.injective (h.trans fix.symm))
    simp only [cost,ite_eq_right e,T,Function.update_of_ne e']
    by_cases it : i = t
    · subst i; simpa [L,hp.endslot] using win
    have na : p i ≠ a := fun h => it (p.injective (h.trans hp.endslot.symm))
    simpa [L,na] using noLoss (hp.loose i it)
  · intro i
    by_cases e : i = ρ
    · subst i; simpa [T] using headR
    by_cases h : i = a
    · subst i; simpa [T,L,an] using headP
    simpa [T,L,e,h] using s.safe_packet nn hr (s.form i e)

theorem Deck.fill2 (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g) (clr : Clear (Edge v ρ B))
    {a b t u : I} (an : a ≠ ρ) (bn : b ≠ ρ) (tn : t ≠ ρ) (un : u ≠ ρ)
    (at' : Walk (Edge v ρ B) a t) (bu : Walk (Edge v ρ B) b u)
    (sep : ¬ Walk (Edge v ρ B) b t)
    {R P Q : Finset G} (hr : v ρ h ≤ value v ρ R)
    (wp : value v t (B t) ≤ value v t P) (wq : value v u (B u) ≤ value v u Q)
    (balance : ∀ x, mark R x + mark P x + mark Q x =
      bit h x + mark (B a) x + mark (B b) x + bit c x + bit d x)
    (headR : Safe v (cost v ρ B R) R) (headP : Safe v (cost v ρ B R) P)
    (headQ : Safe v (cost v ρ B R) Q) : ∃ a : OwnerMap I G, IsEFX v a := by
  obtain ⟨p,pt,pu,step⟩ := join_routes clr at' bu sep
  have fix := (step ρ tn.symm un.symm).resolve_right (fun e => e.1 rfl)
  have ab : a ≠ b := fun e => sep (e ▸ at')
  let L := Function.update B a P
  let J := Function.update L b Q
  let T := Function.update J ρ R
  apply enact ρ B T p R
  · intro x
    have c₁ := count_up B a P x
    have c₂ := count_up L b Q x
    have c₃ := count_up J ρ R x
    change count L x + _ = _ at c₁
    change count J x + _ = _ at c₂
    change count T x + _ = _ at c₃
    have lb : L b = B b := by simp [L,ab.symm]
    have jρ : J ρ = {h} := by simp [J,L,an.symm,bn.symm,s.fix]
    rw [lb] at c₂
    rw [jρ,mark_one] at c₃
    have := s.stock x
    have := balance x
    omega
  · intro i
    by_cases e : i = ρ
    · subst i; simp [cost,T,fix]
    have e' : p i ≠ ρ := fun h => e (p.injective (h.trans fix.symm))
    simp only [cost,ite_eq_right e,T,Function.update_of_ne e']
    by_cases it : i = t
    · subst i; simpa [J,L,pt,ab] using wp
    by_cases iu : i = u
    · subst i; simpa [J,pu] using wq
    have na : p i ≠ a := fun h => it (p.injective (h.trans pt.symm))
    have nb : p i ≠ b := fun h => iu (p.injective (h.trans pu.symm))
    simpa [J,L,na,nb] using noLoss (step i it iu)
  · intro i
    by_cases e : i = ρ
    · subst i; simpa [T] using headR
    by_cases h : i = a
    · subst i; simpa [T,L,J,an,ab] using headP
    by_cases k : i = b
    · subst i; simpa [T,J,bn] using headQ
    simpa [T,L,J,e,h,k] using s.safe_packet nn hr (s.form i e)


/-- Install a replacement at the moment a source path is discharged.
The comparator must pay all active atoms at its endpoint and must give
the two *new* unused labels, not necessarily the old ones. -/
theorem Deck.trial1 (s : Deck v C h ρ B c d) (clr : Clear (Edge v ρ B))
    (_an : a ≠ ρ) (tn : t ≠ ρ) (path : Walk (Edge v ρ B) a t)
    {Y : Finset G} {e f : G} (ec : e ∈ C) (fc : f ∈ C) (ef : e ≠ f)
    (pkt : Packet C Y)
    (pay : ∀ g ∈ C, v t g ≤ value v t Y)
    (bal : ∀ w, mark Y w + bit e w + bit f w = mark (B a) w + bit c w + bit d w) :
    ∃ A, Deck v C h ρ A e f ∧ A t = Y ∧
      (∀ i, i ≠ t → value v i (B i) ≤ value v i (A i)) ∧
      (∀ i, i ≠ t → A i ≠ B i → value v i (B i) < value v i (A i)) ∧
      (a ≠ t → value v a (B a) < value v a (A a)) := by
  obtain ⟨σ,hσ⟩ := route clr path
  have fix := (hσ.loose ρ tn.symm).resolve_right (fun e => e.1 rfl)
  let L := Function.update B a Y
  let A := L ∘ σ
  have at' : A t = Y := by simp [A,L,hσ.endslot]
  have other (i : I) (it : i ≠ t) : A i = B (σ i) := by
    have ia : σ i ≠ a := fun he => it (σ.injective (he.trans hσ.endslot.symm))
    simp [A,L,ia]
  have loss (i : I) (it : i ≠ t) : value v i (B i) ≤ value v i (A i) := by
    rw [other i it]; exact noLoss (hσ.loose _ it)
  refine ⟨A,⟨s.peak,by rw [other _ tn.symm,fix,s.fix],ec,fc,ef,?_,?_,?_⟩,
    at',loss,?_,?_⟩
  · intro i g hg
    by_cases it : i = t
    · rw [it,at']; exact pay _ hg
    · exact (s.paid _ _ hg).trans (loss _ it)
  · intro w
    have z := count_up B a Y w
    have := s.stock w
    have := bal w
    rw [show count A w = count L w from count_perm L σ w]
    change count L w + _ = _ at z
    omega
  · intro i ir
    by_cases it : i = t
    · rw [it,at']; exact pkt
    rw [other i it]
    exact s.form _ (fun e => ir (σ.injective (e.trans fix.symm)))
  · intro i it ch
    rw [other i it] at ch ⊢
    exact ((hσ.loose _ it).resolve_left (fun he => ch (congrArg B he))).2.2
  · intro ne
    rw [other _ ne]
    exact ((hσ.loose _ ne).resolve_left
      (fun he => ne (σ.injective (he.trans hσ.endslot.symm)))).2.2

theorem Deck.trial2 (s : Deck v C h ρ B c d) (clr : Clear (Edge v ρ B))
    (_an : a ≠ ρ) (_bn : b ≠ ρ) (tn : t ≠ ρ) (un : u ≠ ρ)
    (at' : Walk (Edge v ρ B) a t) (bu : Walk (Edge v ρ B) b u)
    (sep : ¬Walk (Edge v ρ B) b t)
    {Y Z : Finset G} {e f : G} (ec : e ∈ C) (fc : f ∈ C) (ef : e ≠ f)
    (py : Packet C Y) (pz : Packet C Z)
    (pay : ∀ g ∈ C, v t g ≤ value v t Y)
    (paz : ∀ g ∈ C, v u g ≤ value v u Z)
    (bal : ∀ w, mark Y w + mark Z w + bit e w + bit f w =
      mark (B a) w + mark (B b) w + bit c w + bit d w) :
    ∃ A, Deck v C h ρ A e f ∧ A t = Y ∧ A u = Z ∧
      (∀ i, i ≠ t → i ≠ u → value v i (B i) ≤ value v i (A i)) ∧
      (∀ i, i ≠ t → i ≠ u → A i ≠ B i → value v i (B i) < value v i (A i)) ∧
      (a ≠ t → a ≠ u → value v a (B a) < value v a (A a)) ∧
      (b ≠ t → b ≠ u → value v b (B b) < value v b (A b)) := by
  obtain ⟨σ,sta,sub,step⟩ := join_routes clr at' bu sep
  have fix := (step ρ tn.symm un.symm).resolve_right (fun e => e.1 rfl)
  have ab : a ≠ b := fun he => sep (he ▸ at')
  let L := Function.update B a Y
  let M := Function.update L b Z
  let A := M ∘ σ
  have ay : A t = Y := by simp [A,M,L,sta,ab]
  have az : A u = Z := by simp [A,M,sub]
  have other (i : I) (it : i ≠ t) (iu : i ≠ u) : A i = B (σ i) := by
    have ia : σ i ≠ a := fun he => it (σ.injective (he.trans sta.symm))
    have ib : σ i ≠ b := fun he => iu (σ.injective (he.trans sub.symm))
    simp [A,M,L,ia,ib]
  have loss (i : I) (it : i ≠ t) (iu : i ≠ u) : value v i (B i) ≤ value v i (A i) := by
    rw [other i it iu]; exact noLoss (step _ it iu)
  refine ⟨A,⟨s.peak,by rw [other _ tn.symm un.symm,fix,s.fix],ec,fc,ef,?_,?_,?_⟩,
    ay,az,loss,?_,?_,?_⟩
  · intro i g hg
    by_cases it : i = t
    · rw [it,ay]; exact pay _ hg
    by_cases iu : i = u
    · rw [iu,az]; exact paz _ hg
    exact (s.paid _ _ hg).trans (loss _ it iu)
  · intro w
    have z := count_up B a Y w
    have zz := count_up L b Z w
    rw [show L b = B b from Function.update_of_ne ab.symm _ _] at zz
    have := s.stock w
    have := bal w
    rw [show count A w = count M w from count_perm M σ w]
    change count L w + _ = _ at z
    change count M w + _ = _ at zz
    omega
  · intro i ir
    by_cases it : i = t
    · rw [it,ay]; exact py
    by_cases iu : i = u
    · rw [iu,az]; exact pz
    rw [other i it iu]
    exact s.form _ (fun e => ir (σ.injective (e.trans fix.symm)))
  · intro i it iu ch
    rw [other i it iu] at ch ⊢
    exact ((step _ it iu).resolve_left (fun he => ch (congrArg B he))).2.2
  · intro ne neu
    rw [other _ ne neu]
    exact ((step _ ne neu).resolve_left
      (fun he => ne (σ.injective (he.trans sta.symm)))).2.2
  · intro net ne
    rw [other _ net ne]
    exact ((step _ net ne).resolve_left
      (fun he => ne (σ.injective (he.trans sub.symm)))).2.2

end
#print axioms Deck.fill2
#print axioms Deck.trial1
#print axioms Deck.trial2
end EFXNPlusFive.Homogeneous

