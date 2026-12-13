import EFXNPlusFive.CommonTopRepair
import EFXNPlusFive.Quartet
import EFXNPlusFive.ProtectedBare
import EFXNPlusFive.ProtectedThree

/-! Physical finishing returns for the one-low-holder argument [1696].
The supplied racks are actual priced stocks. Upstream selector and
source-path implications are deliberately not baked into these lemmas. -/
namespace EFXNPlusFive.Homogeneous.OneLow

open Finset EFXNPlusFive.CommonTopRepair EFXNPlusFive.Quartet

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ}

/-- Regular residual packets have atomic or empty deletion heads. -/
def Small (C : Finset G) (P : Finset G) : Prop :=
  P.card ≤ 1 ∨ (P.card ≤ 2 ∧ P ⊆ C)

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem small_heads {C P : Finset G} (hp : Small C P)
    (i : I) {w : ℝ} (hw : 0 ≤ w) (hC : ∀ x ∈ C, v i x ≤ w) :
    Heads v i P w := by
  intro x hx
  have hc := card_erase_add_one hx
  rcases hp with hone | ⟨htwo,hsub⟩
  · have hz : P.erase x = ∅ := card_eq_zero.mp (by omega)
    simpa [hz,value] using hw
  · by_cases h0 : (P.erase x).card = 0
    · simpa [card_eq_zero.mp h0,value] using hw
    · obtain ⟨z,hz⟩ := card_eq_one.mp (by omega : (P.erase x).card = 1)
      have hzmem : z ∈ P.erase x := hz.symm ▸ mem_singleton_self _
      simpa [hz,value] using hC z (hsub (mem_of_mem_erase hzmem))

/-- After the genuine B shift, the only unassigned stock is the residual
triple R. It can be awarded to the reserve if one of its actual heads
already pays the reserve’s highest active atom. -/
theorem high_head_finish (nn : ∀ i g, 0 ≤ v i g) {C R : Finset G}
    {B : I → Finset G} {ρ : I} {h : G}
    (hmax : ∀ x ∈ C, v ρ x ≤ v ρ h)
    (empty : B ρ = ∅)
    (stock : ∀ x, count B x + mark R x = 1)
    (small : ∀ j, j ≠ ρ → Small C (B j))
    (paid : ∀ i, i ≠ ρ → ∀ x ∈ C, v i x ≤ value v i (B i))
    (guards : ∀ i, i ≠ ρ → Heads v i R (value v i (B i)))
    (high : ∃ x ∈ R, v ρ h ≤ value v ρ (R.erase x)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  let Q := Function.update B ρ R
  have inv (x : G) : count Q x = 1 := by
    have hs := count_up B ρ R x
    have hm : mark (B ρ) x = 0 := by simp [empty,mark]
    rw [hm,add_zero,stock x] at hs
    exact hs
  obtain ⟨x,hx,hhead⟩ := high
  have hval : v ρ h ≤ value v ρ R :=
    hhead.trans (mono_value nn _ (erase_subset _ _))
  have hbudget (i : I) (x : G) (hx : x ∈ C) : v i x ≤ value v i (Q i) := by
    by_cases hi : i = ρ
    · subst i
      simpa [Q] using (hmax x hx).trans hval
    · simpa [Q,hi] using paid i hi x hx
  refine Quartet.finish v Q inv ?_
  intro i j x hxj
  by_cases hj : j = ρ
  · subst j
    rw [show Q ρ = R by simp [Q]] at hxj ⊢
    by_cases hi : i = ρ
    · subst i
      simpa [Q] using mono_value nn ρ (erase_subset x R)
    · simpa [Q,hi] using guards i hi x hxj
  · rw [show Q j = B j by simp [Q,hj]] at hxj ⊢
    exact small_heads (small j hj) i
      (sum_nonneg (fun z _ => nn i z)) (hbudget i) x hxj

omit [Fintype I] [DecidableEq I] in
/-- The alternative with a quiet reserve uses one disjoint triple and
the pair h+d. This lemma accepts either surviving A or B as the second seat.
One low row may lose its former utility: only the head-price guard at that
row is required, not that it retains the old receipt. -/
theorem quiet_finish (nn : ∀ i g, 0 ≤ v i g)
    {C R : Finset G} {L : I → ℝ} {ρ r : I} {h d : G} {B : I → Finset G}
    (hrack : Rack v L ∅ ρ r (R ∪ {h,d}) B)
    (hsep : Disjoint R {h,d})
    (hC : ∀ i x, x ∈ C → v i x ≤ L i)
    (hhC : h ∈ C) (hdC : d ∈ C)
    (hp : L ρ ≤ value v ρ {h,d}) (hr : L r ≤ value v r R)
    (guardρ : Heads v ρ R (v ρ h))
    (out : ∀ i, Other ρ r i → Heads v i R (value v i (B i))) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  apply hrack.finish nn {h,d} R
  · intro z
    rw [mem_union,or_comm]
  · exact fun _ ha hb => disjoint_left.mp hsep hb ha
  · exact ⟨hp,by simp [Heads]⟩
  · exact ⟨hr,by simp [Heads]⟩
  · intro z hz
    exact (guardρ z hz).trans (CommonTopRepair.atom_le nn ρ (mem_insert_self _ _))
  · exact pair_heads nn ((hC r h hhC).trans hr) ((hC r d hdC).trans hr)
  · intro i hi
    refine ⟨pair_heads nn ((hC i h hhC).trans (hrack.paid i hi).1)
      ((hC i d hdC).trans (hrack.paid i hi).1),out i hi⟩

omit [Fintype G] in
/-- Convert actual one-copy stock and two real vacancies into the priced
rack used at the quiet stopping alternatives. -/
theorem rack_of_stock {C F : Finset G} {L : I → ℝ} {p r : I} {B : I → Finset G}
    (hpr : p ≠ r) (hp : B p = ∅) (hr : B r = ∅)
    (stock : ∀ x, count B x + mark F x = 1)
    (small : ∀ i, Other p r i →
      (∃ x, B i = {x}) ∨ ∃ x y, B i = {x,y} ∧ x ∈ C ∧ y ∈ C)
    (hC : ∀ i x, x ∈ C → v i x ≤ L i)
    (prices : ∀ i, Other p r i → L i ≤ value v i (B i)) :
    Rack v L ∅ p r F B := by
  classical
  refine ⟨hpr,?_,?_,?_,?_,?_⟩
  · intro g hg
    have hn : mark F g = 0 := ite_eq_right hg
    have hcount : count B g = 1 := by simpa only [hn,add_zero] using stock g
    by_contra hn'
    have missing (i : I) : g ∉ B i := by
      by_cases hi : i = p
      · simp [hi,hp]
      by_cases hj : i = r
      · simp [hj,hr]
      · exact fun hh => hn' ⟨i,⟨hi,hj⟩,hh⟩
    have hz : count B g = 0 := by simp [count,mark,missing]
    omega
  · intro i _ g hmem hf
    have hf1 : mark F g = 1 := ite_eq_left hf
    have hi1 : mark (B i) g = 1 := ite_eq_left hmem
    have hbound := Quartet.own_le B i g
    have hcount := stock g
    omega
  · intro i j _ _ g hi hj
    exact unique_of_count (by have := stock g; omega) hi hj
  · intro i hi
    rcases small i hi with hbare | ⟨x,y,hp,hx,hy⟩
    · exact Or.inr (Or.inl hbare)
    · exact Or.inr (Or.inr ⟨x,y,hp,(fun r => hC r x hx),(fun r => hC r y hy)⟩)
  · intro i hi
    exact ⟨prices i hi,by simp [Heads]⟩

omit [Fintype G] in
/-- Adding a single remaining atom with literal stock updated accordingly;
the equation remembers the exact newly allocated good. -/
theorem stock_update_empty {B : I → Finset G} {i : I} {S T : Finset G}
    (he : B i = ∅)
    (part : ∀ x, mark S x + mark T x + count B x = 1) :
    ∀ x, count (Function.update B i S) x + mark T x = 1 := by
  intro x
  have hs := count_up B i S x
  have hm : mark (B i) x = 0 := by simp [he,mark]
  rw [hm,add_zero] at hs
  rw [hs]
  have ht := part x
  omega

omit [Fintype I] in
/-- The quiet residual triple menu at the end of [1696]. In the small
branch the B receipt may fall, but its original top x still pays every
triple head; in the large branch B itself can take the triple. The two
witness arguments are demanded only for their actual price branch. -/
theorem quiet_choice (nn : ∀ i g, 0 ≤ v i g)
    {C R K : Finset G} {L : I → ℝ} {ρ a b : I} {h d x : G}
    (hh : h ∈ C) (hd : d ∈ C)
    (hC : ∀ i z, z ∈ C → v i z ≤ L i)
    (hρ : L ρ ≤ v ρ h) (hb : L b ≤ v b x)
    (oldA : K ⊆ R) (ha : L a ≤ value v a K)
    (qρ : Heads v ρ R (v ρ h))
    (disj : Disjoint R {h,d})
    (keepB : v b x ≤ value v b R →
      ∃ B, Rack v L ∅ ρ b (R ∪ {h,d}) B ∧
        ∀ i, Other ρ b i → Heads v i R (value v i (B i)))
    (useA : value v b R < v b x →
      ∃ B, Rack v L ∅ ρ a (R ∪ {h,d}) B ∧ x ∈ B b ∧
        ∀ i, Other ρ a i → i ≠ b → Heads v i R (value v i (B i))) :
    ∃ o : OwnerMap I G, IsEFX v o := by
  have hroom : L ρ ≤ value v ρ {h,d} :=
    hρ.trans (CommonTopRepair.atom_le nn ρ (mem_insert_self _ _))
  by_cases hbig : v b x ≤ value v b R
  · obtain ⟨B,hB,hBpaid⟩ := keepB hbig
    exact quiet_finish nn hB disj hC hh hd hroom (hb.trans hbig) qρ hBpaid
  · have hsmall := lt_of_not_ge hbig
    obtain ⟨B,hB,hxB,hBpaid⟩ := useA hsmall
    refine quiet_finish nn hB disj hC hh hd hroom (ha.trans (mono_value nn a oldA)) qρ ?_
    intro i hi
    by_cases eq : i = b
    · subst i
      intro z _
      exact (mono_value nn b (erase_subset z R)).trans
        (hsmall.le.trans (CommonTopRepair.atom_le nn b hxB))
    · exact hBpaid i hi eq

section DeckReturns
variable {C : Finset G} {ρ a b t : I} {B : I → Finset G} {h c d u w x y : G}

omit [Fintype G] in
theorem packet_small {S : Finset G} (hs : Packet C S) :
    (∃ q, S = {q}) ∨ ∃ p q, S = {p,q} ∧ p ∈ C ∧ q ∈ C := by
  rcases hs with ⟨q,_,he⟩ | ⟨hc,hsub⟩
  · exact Or.inl ⟨q,he⟩
  · obtain ⟨p,q,_,rfl⟩ := card_eq_two.mp hc
    exact Or.inr ⟨p,q,rfl,hsub (by simp),hsub (by simp)⟩

omit [Fintype G] in
/-- Updating the actual three vacated slots and carrying the permutation
elsewhere preserves the exact stock. The new central free set is the
residual triple plus h+d; no predecessor label is counted twice. -/
theorem released_quiet_stock (s : Deck v C h ρ B c d)
    (an : a ≠ ρ) (bn : b ≠ ρ) (ab : a ≠ b)
    {P U V : Finset G} (σ : Equiv.Perm I)
    (hs : ∀ g, mark P g + mark U g + mark V g =
      mark (B a) g + mark (B b) g + bit h g + bit c g + bit d g) :
    ∀ g, count ((Function.update (Function.update (Function.update B ρ ∅) a P) b U) ∘ σ) g
      + mark V g = 1 := by
  intro g
  let L := Function.update B ρ (∅ : Finset G)
  let M := Function.update L a P
  let N := Function.update M b U
  change count (N ∘ σ) g + mark V g = 1
  rw [count_perm]
  have c₁ := count_up B ρ (∅ : Finset G) g
  have c₂ := count_up L a P g
  have c₃ := count_up M b U g
  have ma : L a = B a := by simp [L,an]
  have mb : M b = B b := by simp [M,L,ab.symm,bn]
  rw [ma] at c₂
  rw [mb] at c₃
  rw [s.fix,mark_one,show mark (∅ : Finset G) g = 0 by simp [mark]] at c₁
  change count L g + _ = _ at c₁
  change count M g + _ = _ at c₂
  change count N g + _ = _ at c₃
  have hstock := s.stock g
  have hsum := hs g
  omega

/-- The precise quiet menu once all three residual heads are known to be
paid. If the residual triple is too cheap for B, give it to A and leave
B on x+c; otherwise use the actual A-to-t shift and give the triple to B.
Both allocations use the same physical free stock and make no historical
claim about any other route. -/
theorem quiet_from_deck (s : Deck v C h ρ B c d)
    (nn : ∀ i g, 0 ≤ v i g) (clear : Clear (Edge v ρ B))
    (an : a ≠ ρ) (bn : b ≠ ρ) (ab : a ≠ b) (tn : t ≠ ρ)
    (p : Walk (Edge v ρ B) a t) (noB : ¬ Walk (Edge v ρ B) b t)
    (aB : B a = {u,w})
    (xC : x ∈ C) (bTop : Top v C b x)
    (win : value v t (B t) ≤ value v t {x,c})
    (rem : ∀ g, mark ({x,c} : Finset G) g + mark ({u,w,y} ∪ {h,d}) g =
      mark (B a) g + mark (B b) g + bit h g + bit c g + bit d g)
    (disj : Disjoint ({u,w,y} : Finset G) {h,d})
    (quiet : Heads v ρ {u,w,y} (v ρ h))
    (heads : ∀ i, i ≠ ρ → Heads v i {u,w,y} (value v i (B i))) :
    ∃ o : OwnerMap I G, IsEFX v o := by
  let F : Finset G := {u,w,y} ∪ {h,d}
  let L : I → ℝ := fun i => if i = ρ then v ρ h else
    if i = b then v b x else value v i (B i)
  have ha : L a ≤ value v a (B a) := by simp [L,an,ab]
  have hb : L b ≤ v b x := by simp [L,bn]
  have hρ : L ρ ≤ v ρ h := by simp [L]
  have hfloor (i : I) (g : G) (hg : g ∈ C) : v i g ≤ L i := by
    by_cases hi : i = ρ
    · subst i
      simpa [L] using s.peak.2 g hg
    · by_cases hib : i = b
      · subst i
        simpa [L,bn] using bTop.2 g hg
      · simpa [L,hi,hib] using s.paid i g hg
  apply quiet_choice nn s.peak.1 s.pd hfloor hρ hb
      (K := B a) (by rw [aB]; simp) ha quiet disj
  · intro _
    obtain ⟨σ,hσ⟩ := route clear p
    have σρ : σ ρ = ρ := (hσ.loose ρ tn.symm).resolve_right (fun he => he.1 rfl)
    have σb : σ b = b := by
      by_contra hn
      exact noB (hσ.along b hn).2
    let Q := (Function.update (Function.update (Function.update B ρ ∅) a {x,c}) b ∅) ∘ σ
    have qb : Q b = ∅ := by simp [Q,σb]
    have qp : Q ρ = ∅ := by simp [Q,σρ,bn.symm,an.symm]
    have hstock : ∀ g, count Q g + mark F g = 1 := by
      apply released_quiet_stock s an bn ab σ
      intro g
      simpa [F,mark] using rem g
    have qT : Q t = {x,c} := by
      simp [Q,hσ.endslot,ab]
    have qr (i : I) (hi : Other ρ b i) (hit : i ≠ t) :
        Q i = B (σ i) := by
      have nρ : σ i ≠ ρ := fun he => hi.1 (σ.injective (he.trans σρ.symm))
      have nb : σ i ≠ b := fun he => hi.2 (σ.injective (he.trans σb.symm))
      have na : σ i ≠ a := fun he => hit (σ.injective (he.trans hσ.endslot.symm))
      simp [Q,nρ,na,nb]
    have no_loss (i : I) (hi : Other ρ b i) : value v i (B i) ≤ value v i (Q i) := by
      by_cases hit : i = t
      · subst i
        simpa [qT] using win
      · rw [qr i hi hit]
        exact noLoss (hσ.loose i hit)
    refine ⟨Q,rack_of_stock (p := ρ) (r := b) bn.symm qp qb hstock ?_
      hfloor (fun i hi => by simpa [L,hi.1,hi.2] using no_loss i hi),?_⟩
    · intro i hi
      by_cases hit : i = t
      · subst i
        exact Or.inr ⟨x,c,qT,xC,s.pc⟩
      · rw [qr i hi hit]
        exact packet_small (s.form _ (fun e => hi.1 (σ.injective (e.trans σρ.symm))))
    · intro i hi z hz
      exact (heads i hi.1 z hz).trans (no_loss i hi)
  · intro _
    let Q := Function.update (Function.update (Function.update B ρ ∅) a ∅) b {x,c}
    have qp : Q ρ = ∅ := by simp [Q,bn.symm,an.symm]
    have qa : Q a = ∅ := by simp [Q,ab]
    have qb : Q b = {x,c} := by simp [Q]
    have qr (i : I) (hi : Other ρ a i) (hib : i ≠ b) : Q i = B i := by
      simp [Q,hi.1,hi.2,hib]
    have hstock : ∀ g, count Q g + mark F g = 1 := by
      have hstock' := released_quiet_stock s an bn ab (Equiv.refl I)
        (P := ∅) (U := {x,c}) (V := F) (fun g => by simpa [F,mark] using rem g)
      simpa [Q,Function.comp_def] using hstock'
    refine ⟨Q,rack_of_stock an.symm qp qa hstock ?_ hfloor ?_,?_,?_⟩
    · intro i hi
      by_cases hib : i = b
      · subst i
        exact Or.inr ⟨x,c,qb,xC,s.pc⟩
      · rw [qr i hi hib]
        exact packet_small (s.form _ hi.1)
    · intro i hi
      by_cases hib : i = b
      · subst i
        rw [qb]
        exact hb.trans (CommonTopRepair.atom_le nn b (mem_insert_self _ _))
      · rw [qr i hi hib]
        simp [L,hi.1,hib]
    · rw [qb]
      exact mem_insert_self _ _
    · intro i hi hib
      rw [qr i hi hib]
      exact heads i hi.1

/-- In the quiet branch the inventory identity follows from old
disjointness and the two actual spare labels, not from a price model. -/
theorem quiet_exact (s : Deck v C h ρ B c d)
    (nn : ∀ i g, 0 ≤ v i g) (clear : Clear (Edge v ρ B))
    (an : a ≠ ρ) (bn : b ≠ ρ) (ab : a ≠ b) (tn : t ≠ ρ)
    (p : Walk (Edge v ρ B) a t) (noB : ¬ Walk (Edge v ρ B) b t)
    (aB : B a = {u,w}) (bB : B b = {x,y})
    (uw : u ≠ w) (xy : x ≠ y)
    (xC : x ∈ C) (bTop : Top v C b x)
    (win : value v t (B t) ≤ value v t {x,c})
    (quiet : Heads v ρ {u,w,y} (v ρ h))
    (heads : ∀ i, i ≠ ρ → Heads v i {u,w,y} (value v i (B i))) :
    ∃ o : OwnerMap I G, IsEFX v o := by
  have hu : u ∈ B a := by rw [aB]; exact mem_insert_self ..
  have hw : w ∈ B a := by rw [aB]; simp
  have hx : x ∈ B b := by rw [bB]; exact mem_insert_self ..
  have hy : y ∈ B b := by rw [bB]; simp
  have dh : d ≠ h := s.flip.ch
  have xc : x ≠ c := fun he => s.free b (he ▸ hx)
  have uy : u ≠ y := s.no_cross ab hu hy
  have wy : w ≠ y := s.no_cross ab hw hy
  have sep : Disjoint ({u,w,y} : Finset G) {h,d} := by
    apply disjoint_left.mpr
    intro g hg hhd
    rcases mem_insert.mp hg with ge | gww
    · subst g
      rcases mem_insert.mp hhd with eh | ed
      · exact s.away an (eh ▸ hu)
      · exact s.flip.free a ((mem_singleton.mp ed) ▸ hu)
    · rcases mem_insert.mp gww with ge | gyy
      · subst g
        rcases mem_insert.mp hhd with eh | ed
        · exact s.away an (eh ▸ hw)
        · exact s.flip.free a ((mem_singleton.mp ed) ▸ hw)
      · rw [mem_singleton.mp gyy] at hhd
        rcases mem_insert.mp hhd with eh | ed
        · exact s.away bn (eh ▸ hy)
        · exact s.flip.free b ((mem_singleton.mp ed) ▸ hy)
  refine quiet_from_deck s nn clear an bn ab tn p noB aB xC bTop win ?_ sep quiet heads
  intro g
  have hu' : mark ({u,w,y} ∪ {h,d}) g = mark {u,w,y} g + mark {h,d} g := by
    by_cases hl : g ∈ ({u,w,y} : Finset G)
    · have hn : g ∉ ({h,d} : Finset G) := fun hp => disjoint_left.mp sep hl hp
      simp only [mark,mem_union,hl,hn,true_or,ite_true,ite_false,add_zero]
    · by_cases hp : g ∈ ({h,d} : Finset G) <;> simp only [mark,mem_union,hl,hp,false_or,ite_true,ite_false,zero_add]
  rw [hu',mark_two xc,mark_three uw uy wy,mark_two dh.symm,aB,bB,mark_two uw,mark_two xy]
  omega

/-- Expensive residual head, with the direct B shift to h+d.
The two paid moves are routed simultaneously as actual permutations. -/
theorem direct_high_exact (s : Deck v C h ρ B c d)
    (nn : ∀ i g, 0 ≤ v i g) (clear : Clear (Edge v ρ B))
    {z : I} (an : a ≠ ρ) (bn : b ≠ ρ) (ab : a ≠ b) (tn : t ≠ ρ) (zn : z ≠ ρ)
    (p : Walk (Edge v ρ B) a t) (q : Walk (Edge v ρ B) b z)
    (noB : ¬ Walk (Edge v ρ B) b t)
    (aB : B a = {u,w}) (bB : B b = {x,y})
    (uw : u ≠ w) (xy : x ≠ y) (xC : x ∈ C)
    (winA : value v t (B t) ≤ value v t {x,c})
    (winB : value v z (B z) ≤ value v z {h,d})
    (high : ∃ e ∈ ({u,w,y} : Finset G), v ρ h ≤ value v ρ (({u,w,y} : Finset G).erase e))
    (heads : ∀ i, i ≠ ρ → Heads v i {u,w,y} (value v i (B i))) :
    ∃ o : OwnerMap I G, IsEFX v o := by
  have hu : u ∈ B a := by rw [aB]; exact mem_insert_self ..
  have hw : w ∈ B a := by rw [aB]; simp
  have hx : x ∈ B b := by rw [bB]; exact mem_insert_self ..
  have hy : y ∈ B b := by rw [bB]; simp
  have dh : d ≠ h := s.flip.ch
  have xc : x ≠ c := fun he => s.free b (he ▸ hx)
  have uy : u ≠ y := s.no_cross ab hu hy
  have wy : w ≠ y := s.no_cross ab hw hy
  obtain ⟨e,_,he⟩ := high
  have hr : v ρ h ≤ value v ρ ({u,w,y} : Finset G) :=
    he.trans (mono_value nn ρ (erase_subset e _))
  refine s.fill2 nn clear an bn tn zn p q noB hr winA winB ?_ ?_
    (s.safe_pair hr xC s.pc xc) (s.safe_pair hr s.peak.1 s.pd dh.symm)
  · intro g
    rw [mark_three uw uy wy,mark_two xc,mark_two dh.symm,aB,bB,mark_two uw,mark_two xy]
    omega
  · intro i g hg
    by_cases hi : i = ρ
    · subst i
      simpa [cost] using mono_value nn ρ (erase_subset g ({u,w,y} : Finset G))
    · simpa [cost,hi] using heads i hi g hg

/-- The first high-first comparison in [1696]: along a strict A-to-t
return, no paid pair can be put at B from the residual four labels.
This is a physical selector comparison with two actual unused labels.
It allows B to lose its old receipt, but does not allow any earlier loss. -/
theorem residual_four_cheap (s : Deck v C h ρ B c d) {priority : I → ℕ}
    (o : Optimal v C h ρ B priority)
    (an : a ≠ ρ) (bn : b ≠ ρ) (ab : a ≠ b) (tn : t ≠ ρ)
    (highFirst : priority a < priority b)
    (p : Walk (Edge v ρ B) a t) (noB : ¬Walk (Edge v ρ B) b t)
    {Y R : Finset G} (hy : Packet C Y) (hR : R ⊆ C) (hRc : R.card = 4)
    (win : value v t (B t) < value v t Y)
    (stock : ∀ g, mark Y g + mark R g = mark (B a) g + mark (B b) g + bit c g + bit d g) :
    ∀ Q ⊆ R, Q.card = 2 → ∃ g ∈ C, value v b Q < v b g := by
  classical
  intro Q hsub hQc
  by_contra! hfund
  have hdiff : (R \ Q).card = 2 := by rw [card_sdiff_of_subset hsub,hRc,hQc]
  obtain ⟨e,f,ef,heq⟩ := card_eq_two.mp hdiff
  have ec : e ∈ C := hR (mem_sdiff.mp (heq.symm ▸ mem_insert_self _ _)).1
  have fc : f ∈ C := hR (mem_sdiff.mp (heq.symm ▸ (by simp : f ∈ ({e,f} : Finset G)))).1
  have hmark (g : G) : mark Q g + bit e g + bit f g = mark R g := by
    rw [add_assoc, ← mark_two ef,← heq]
    by_cases hg : g ∈ Q
    · have hR' : g ∈ R := hsub hg
      have hm : g ∉ R \ Q := fun hh => (mem_sdiff.mp hh).2 hg
      simp only [mark,hg,hR',hm,ite_true,ite_false,add_zero]
    · by_cases hR' : g ∈ R
      · have hm : g ∈ R \ Q := mem_sdiff.mpr ⟨hR',hg⟩
        simp only [mark,hg,hR',hm,ite_false,zero_add]
      · have hm : g ∉ R \ Q := fun hh => hR' (mem_sdiff.mp hh).1
        simp only [mark,hg,hR',hm,ite_false,zero_add]
  have ntb : t ≠ b := fun he => noB (by subst t; exact .refl)
  obtain ⟨A,dA,ay,_,weak,_,gain,_⟩ :=
    s.trial2 (o.clear s) an bn tn bn p (show Walk (Edge v ρ B) b b from .refl) noB
      ec fc ef hy (.inr ⟨hQc,hsub.trans hR⟩)
      (fun g hg => (s.paid t g hg).trans win.le) hfund
      (fun g => by have := stock g; have := hmark g; omega)
  apply o.earlier dA highFirst
  · intro k hk
    by_cases ht : k = t
    · subst k
      rw [ay]
      exact win.le
    · exact weak k ht hk
  · by_cases eq : a = t
    · subst a
      rw [ay]
      exact win
    · exact gain eq ab

omit [Fintype I] [Fintype G] [DecidableEq I] in
/-- A top of the low holder cannot lie in the rejected four-set.
The only genuine alternative to x is an arm of the retained third pair. -/
theorem top_or_third (nn : ∀ i g, 0 ≤ v i g)
    {b j : I} {B : I → Finset G} {C R : Finset G} {h c x f : G}
    (ht : Top v C b f) (hx : x ∈ C)
    (hh : v b h < v b x) (hc : v b c < v b x)
    (stock : ∀ g ∈ C, g = x ∨ g = h ∨ g = c ∨ g ∈ R ∨ g ∈ B j)
    (hcR : R.card = 4)
    (cheap : ∀ Q ⊆ R, Q.card = 2 → ∃ g ∈ C, value v b Q < v b g) :
    f = x ∨ f ∈ B j := by
  have hxf := ht.2 x hx
  rcases stock f ht.1 with h | h | hh' | hf | h
  · exact Or.inl h
  · exact (not_lt_of_ge hxf (h.symm ▸ hh)).elim
  · exact (not_lt_of_ge hxf (hh'.symm ▸ hc)).elim
  · have hErase := card_erase_add_one hf
    obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < (R.erase f).card)
    have hr' := mem_erase.mp hr
    have heq := hr'.1.symm
    have hsub : ({f,r} : Finset G) ⊆ R := by
      intro g hg
      rcases mem_insert.mp hg with rfl | h
      · exact hf
      · exact (mem_singleton.mp h).symm ▸ hr'.2
    obtain ⟨g,hg,hbad⟩ := cheap {f,r} hsub (card_pair heq)
    have hp : v b f ≤ value v b {f,r} :=
      CommonTopRepair.atom_le nn b (mem_insert_self _ _)
    exact (not_lt_of_ge ((ht.2 _ hg).trans hp) hbad).elim
  · exact Or.inr h

/-- The only possible better top than x at the low holder is in the
real third slot. The inference derives the nine-label partition and
the strict spare bound from the actual deck. -/
theorem low_top_from_cheap (s : Deck v C h ρ B c d) {priority : I → ℕ} {j : I}
    (o : Optimal v C h ρ B priority) (nn : ∀ i g, 0 ≤ v i g)
    (hc : C.card = 9) (an : a ≠ ρ) (bn : b ≠ ρ) (jn : j ≠ ρ)
    (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    (aB : B a = {u,w}) (bB : B b = {x,y})
    (uw : u ≠ w) (xy : x ≠ y)
    (jactive : B j ⊆ C) (hh : v b h < v b x)
    (gen : Function.Injective (value v b))
    (cheap : ∀ Q ⊆ ({u,w,y,d} : Finset G), Q.card = 2 →
      ∃ g ∈ C, value v b Q < v b g)
    {f : G} (ht : Top v C b f) : f = x ∨ f ∈ B j := by
  obtain ⟨uc,wc,_,_,_,_,ud,wd⟩ := s.pair_info an aB uw
  obtain ⟨xc,yc,_,_,xcf,_,_,yd⟩ := s.pair_info bn bB xy
  have hu : u ∈ B a := by simp [aB]
  have hw : w ∈ B a := by simp [aB]
  have hy : y ∈ B b := by simp [bB]
  have uy : u ≠ y := s.no_cross ab hu hy
  have wy : w ≠ y := s.no_cross ab hw hy
  have cprice : v b c < v b x := by
    have hswap : B b = {y,x} := by rw [bB,pair_comm]
    have hle := o.arm_pad s bn hswap xy.symm
    have hn : v b c ≠ v b x := by
      intro he
      have he' : value v b {c} = value v b {x} := by simpa only [v_one] using he
      have hcase : ({c} : Finset G) = {x} := gen he'
      exact xcf (singleton_inj.mp hcase).symm
    exact lt_of_le_of_ne hle hn
  let P := chargedRows C B
  have Pρ : ρ ∈ P := mem_chargedRows.mpr (by rw [s.fix]; exact singleton_subset_iff.mpr s.peak.1)
  have Pa : a ∈ P := mem_chargedRows.mpr (by rw [aB]; exact insert_subset uc (singleton_subset_iff.mpr wc))
  have Pb : b ∈ P := mem_chargedRows.mpr (by rw [bB]; exact insert_subset xc (singleton_subset_iff.mpr yc))
  have Pj : j ∈ P := mem_chargedRows.mpr jactive
  have hP : ({a,b,j,ρ} : Finset I) = P := by
    apply eq_of_subset_of_card_le
    · exact insert_subset Pa (insert_subset Pb (insert_subset Pj (singleton_subset_iff.mpr Pρ)))
    · have hp : P.card = 4 := (s.reserve hc).four
      have hfour : ({a,b,j,ρ} : Finset I).card = 4 := by simp [an,bn,jn,ab,aj,bj]
      omega
  apply top_or_third nn ht xc hh cprice _ _ cheap
  · intro g hg
    by_cases gC : g = c
    · exact Or.inr (Or.inr (Or.inl gC))
    by_cases gD : g = d
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [gD]))))
    obtain ⟨i,hi⟩ := s.cover gC gD
    have hip : i ∈ P := by
      by_cases ei : i = ρ
      · simpa [ei] using Pρ
      · rcases s.form i ei with ⟨q,hq,eq⟩ | hpair
        · rw [eq,mem_singleton] at hi
          exact (hq (hi ▸ hg)).elim
        · exact mem_chargedRows.mpr hpair.2
    rw [← hP,mem_insert,mem_insert,mem_insert,mem_singleton] at hip
    rcases hip with ei | ei | ei | ei
    · subst i
      rw [aB,mem_insert,mem_singleton] at hi
      exact Or.inr (Or.inr (Or.inr (Or.inl (by rcases hi with rfl|rfl <;> simp))))
    · subst i
      rw [bB,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (ei ▸ hi))))
    · subst i
      rw [s.fix,mem_singleton] at hi
      exact Or.inr (Or.inl hi)
  · simp [uw,uy,wy,ud,wd,yd]

#print axioms low_top_from_cheap
/-- Expensive residual head with a simultaneous re-pad of the third
source. Each path consumes only its own original slot, and the labelled
stock equation accounts for the actual reserved triple and all three pairs. -/
theorem high_three_returns (s : Deck v C h ρ B c d)
    (nn : ∀ i g, 0 ≤ v i g) (clear : Clear (Edge v ρ B))
    {j z k : I} (an : a ≠ ρ) (bn : b ≠ ρ) (jn : j ≠ ρ)
    (tn : t ≠ ρ) (zn : z ≠ ρ) (kn : k ≠ ρ)
    (p : Walk (Edge v ρ B) a t) (q : Walk (Edge v ρ B) b z)
    (r : Walk (Edge v ρ B) j k)
    (st : Separated (Edge v ρ B) a t b z)
    (su : Separated (Edge v ρ B) a t j k)
    (sv : Separated (Edge v ρ B) b z j k)
    {R P Q Y : Finset G}
    (high : ∃ e ∈ R, v ρ h ≤ value v ρ (R.erase e))
    (wP : value v t (B t) ≤ value v t P)
    (wQ : value v z (B z) ≤ value v z Q)
    (wY : value v k (B k) ≤ value v k Y)
    (bal : ∀ g, mark R g + mark P g + mark Q g + mark Y g =
      bit h g + mark (B a) g + mark (B b) g + mark (B j) g + bit c g + bit d g)
    (headR : ∀ i, i ≠ ρ → Heads v i R (value v i (B i)))
    (pp : P.card ≤ 2 ∧ P ⊆ C) (pq : Q.card ≤ 2 ∧ Q ⊆ C)
    (py : Y.card ≤ 2 ∧ Y ⊆ C) :
    ∃ o : OwnerMap I G, IsEFX v o := by
  obtain ⟨e,_,he⟩ := high
  have hr : v ρ h ≤ value v ρ R := he.trans (mono_value nn ρ (erase_subset e _))
  have bu (i : I) : 0 ≤ cost v ρ B R i := (nn i h).trans (s.budget hr i h s.peak.1)
  have acute {K : Finset G} (hk : K.card ≤ 2 ∧ K ⊆ C) : Safe v (cost v ρ B R) K :=
    fun i => small_heads (.inr hk) i (bu i) (s.budget hr i)
  have hsR : Safe v (cost v ρ B R) R := by
    intro i e he
    by_cases hi : i = ρ
    · subst i
      simpa [cost] using mono_value nn ρ (erase_subset e R)
    · simpa [cost,hi] using headR i hi e he
  exact s.fill3 nn clear an bn jn tn zn kn p q r st su sv hr wP wQ wY
    bal hsR (acute pp) (acute pq) (acute py)

#print axioms high_three_returns
#print axioms top_or_third
#print axioms residual_four_cheap
#print axioms direct_high_exact
#print axioms quiet_exact
#print axioms quiet_from_deck
end DeckReturns
#print axioms quiet_choice
#print axioms rack_of_stock
#print axioms high_head_finish
#print axioms quiet_finish
end EFXNPlusFive.Homogeneous.OneLow
