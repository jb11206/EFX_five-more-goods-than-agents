import EFXNPlusFive.ThreeTopScene

/-!
# Composing physical blocks without identifying equal-valued goods

A local assignment covers exactly its stated inventory.  Own-block
deletions use actual receipts; every other deletion is quoted to a
common lower price.  An optional shape contract permits the same
assembly to conclude a paid-four entrance rather than a completion.
-/

namespace EFXNPlusFive.ThreeTop
open Finset

variable {I G : Type*} [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {p : I → ℝ} {R S T X Y D : Finset G}
  {K H : Finset I} {W : I → Finset G} {d : I → G} {i : I}
  {reg : Prop} {a b : ℕ}

def Shape (D : Finset G) (K : Finset I) (W : I → Finset G) (a : ℕ) : Prop :=
  ∃ A ⊆ K, A.card = a ∧ (∀ k ∈ A, (W k).card = 2 ∧ W k ⊆ D) ∧
    ∀ k ∈ K, k ∉ A → ∃ g ∉ D, W k = {g}

def Service (v : I → G → ℝ) (p : I → ℝ) (reg : Prop) (D : Finset G)
    (K : Finset I) (S : Finset G) (a : ℕ) : Prop :=
  ∃ W : I → Finset G, K.biUnion W = S ∧
    (∀ i ∈ K, ∀ j ∈ K, ∀ g ∈ W i, g ∈ W j → i = j) ∧
    (∀ i ∈ K, p i ≤ value v i (W i)) ∧
    (∀ i j, j ∈ K → ∀ g ∈ W j, value v i ((W j).erase g) ≤
      if i ∈ K then value v i (W i) else p i) ∧ (reg → Shape D K W a)

theorem Service.merge (h : Service v p reg D K S a) (l : Service v p reg D H T b)
    (hs : Disjoint S T) (hk : Disjoint K H) : Service v p reg D (K ∪ H) (S ∪ T) (a+b) := by
  classical
  obtain ⟨W,hw,hu,hpay,hhead,hsh⟩ := h
  obtain ⟨B,hb,hbu,hbp,hbh,hbs⟩ := l
  let V := fun i => if i ∈ K then W i else B i
  have h1 (i : I) (hi : i ∈ K) : V i = W i := ite_eq_left hi
  have h2 (i : I) (hi : i ∈ H) : V i = B i :=
    ite_eq_right (fun hh => disjoint_left.mp hk hh hi)
  have hcross (i : I) (hi : i ∈ K) (j : I) (hj : j ∈ H) (g : G)
      (ha : g ∈ V i) (hc : g ∈ V j) : False := by
    rw [h1 i hi] at ha
    rw [h2 j hj] at hc
    exact disjoint_left.mp hs (by rw [← hw]; exact mem_biUnion.mpr ⟨i,hi,ha⟩)
      (by rw [← hb]; exact mem_biUnion.mpr ⟨j,hj,hc⟩)
  have hprice (i : I) (hi : i ∈ K ∪ H) : p i ≤ value v i (V i) := by
    rcases mem_union.mp hi with hm|hm
    · rw [h1 i hm]; exact hpay _ hm
    rw [h2 i hm]; exact hbp _ hm
  refine ⟨V,?_,?_,hprice,?_,?_⟩
  · have he1 : K.biUnion V = S := (biUnion_congr rfl h1).trans hw
    have he2 : H.biUnion V = T := (biUnion_congr rfl h2).trans hb
    rw [union_biUnion,he1,he2]
  · intro i hi j hj g ha hc
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · rw [h1 i hi] at ha
      rw [h1 j hj] at hc
      exact hu i hi j hj g ha hc
    · exact False.elim (hcross i hi j hj g ha hc)
    · exact False.elim (hcross j hj i hi g hc ha)
    rw [h2 i hi] at ha
    rw [h2 j hj] at hc
    exact hbu i hi j hj g ha hc
  · intro i j hj g hg
    have hp : p i ≤ if i ∈ K ∪ H then value v i (V i) else p i := by
      split
      · exact hprice _ ‹_›
      exact le_rfl
    rcases mem_union.mp hj with hj|hj
    · rw [h1 j hj] at hg ⊢
      apply (hhead i j hj g hg).trans
      by_cases hi : i ∈ K
      · rw [ite_eq_left hi,ite_eq_left (mem_union_left H hi),h1 i hi]
      rw [ite_eq_right hi]
      exact hp
    rw [h2 j hj] at hg ⊢
    apply (hbh i j hj g hg).trans
    by_cases hi : i ∈ H
    · rw [ite_eq_left hi,ite_eq_left (mem_union_right K hi),h2 i hi]
    rw [ite_eq_right hi]
    exact hp
  · intro hreg
    obtain ⟨A,ha,ha',hpa,hba⟩ := hsh hreg
    obtain ⟨B',hc,hc',hpc,hbc⟩ := hbs hreg
    refine ⟨A ∪ B',union_subset_union ha hc,by
      rw [card_union_of_disjoint (Disjoint.mono ha hc hk),ha',hc'],?_,?_⟩
    · intro i hi
      rcases mem_union.mp hi with hi|hi
      · rw [h1 i (ha hi)]; exact hpa i hi
      rw [h2 i (hc hi)]; exact hpc i hi
    intro i hi hn
    rcases mem_union.mp hi with hi|hi
    · rw [h1 i hi]; exact hba i hi (fun h => hn (mem_union_left _ h))
    rw [h2 i hi]; exact hbc i hi (fun h => hn (mem_union_right _ h))

theorem Service.packet (hv : ∀ r g, 0 ≤ v r g) (hp : p i ≤ value v i X)
    (hhead : ∀ r, r ≠ i → ∀ g ∈ X, value v r (X.erase g) ≤ p r)
    (hshape : reg → X.card = 2 ∧ X ⊆ D) : Service v p reg D {i} X 1 := by
  refine ⟨fun _ => X,by simp,?_,?_,?_,?_⟩
  · intro r hr j hj _ _ _
    exact (mem_singleton.mp hr).trans (mem_singleton.mp hj).symm
  · intro r hr; rwa [mem_singleton.mp hr]
  · intro r j _ g hg
    split
    · exact value_mono_of_nonnegative v hv _ (erase_subset _ _)
    exact hhead _ (fun h => ‹r ∉ ({i} : Finset I)› (mem_singleton.mpr h)) g hg
  · intro ht
    exact ⟨{i},Subset.refl _,card_singleton _,fun _ _ => hshape ht,
      fun _ h hn => False.elim (hn h)⟩

theorem Service.pair (hv : ∀ r g, 0 ≤ v r g) (hp : p i ≤ value v i X)
    (h2 : X.card = 2) (hs : X ⊆ D) (hh : ∀ r g, g ∈ D → v r g ≤ p r) :
    Service v p reg D {i} X 1 := by
  apply Service.packet hv hp _ (fun _ => ⟨h2,hs⟩)
  intro r _ g hg
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (X.erase g).card = 1 by rw [card_erase_of_mem hg,h2])
  have hm : x ∈ X := mem_of_mem_erase (by rw [hx]; exact mem_singleton_self _)
  simpa [hx,value] using hh r x (hs hm)

theorem Service.bare (hd : Set.InjOn d ↑K) (hpay : ∀ i ∈ K, p i ≤ v i (d i))
    (h0 : ∀ i, 0 ≤ p i) (hn : reg → ∀ i ∈ K, d i ∉ D) :
    Service v p reg D K (K.image d) 0 := by
  refine ⟨fun i => {d i},by ext; simp [eq_comm],?_,?_,?_,?_⟩
  · intro i hi j hj g hg hg'
    exact hd hi hj ((mem_singleton.mp hg).symm.trans (mem_singleton.mp hg'))
  · intro i hi
    simpa [value] using hpay i hi
  · intro i _ _ g hg
    rw [mem_singleton] at hg
    rw [hg,erase_singleton]
    split
    · simpa [value] using (h0 i).trans (hpay i ‹_›)
    simpa [value] using h0 i
  · intro h
    exact ⟨∅,empty_subset _,card_empty,fun _ hm => False.elim (notMem_empty _ hm),
      fun k hk _ => ⟨_,hn h k hk,rfl⟩⟩

theorem Service.finish [Fintype I] [Fintype G] (h : Service v p reg D univ S a)
    (hfour : reg → a = 4 ∧ ∀ g ∉ D, g ∈ S) (hefx : ¬reg → S = univ)
    (hbudget : reg → ∀ i g, g ∈ D → v i g ≤ p i) :
    (∃ A : OwnerMap I G, IsEFX v A) ∨ ∃ D' P W, PaidFour v D' P W := by
  obtain ⟨W,hw,hu,hp,hh,hs⟩ := h
  have hcov (g : G) (hg : g ∈ S) : ∃ i, g ∈ W i := by
    rw [← hw] at hg
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hg
    exact ⟨i,hi⟩
  have huniq : ∀ i j g, g ∈ W i → g ∈ W j → i = j :=
    fun i j => hu i (mem_univ i) j (mem_univ j)
  by_cases ht : reg
  · right
    obtain ⟨A,_,hcard,hact,hbare⟩ := hs ht
    refine ⟨D,A,W,⟨hcard.trans (hfour ht).1,hact,fun k => hbare _ (mem_univ k),
      fun g hg => hcov _ ((hfour ht).2 g hg),huniq,?_⟩⟩
    intro i g hg
    exact (hbudget ht i g hg).trans (hp _ (mem_univ _))
  left
  refine exists_efx_of_bundles v W (fun g => hcov g (by rw [hefx ht]; exact mem_univ _))
    huniq ?_
  intro i j g hg
  simpa only [ite_eq_left (mem_univ i)] using hh i j (mem_univ j) g hg

end EFXNPlusFive.ThreeTop
