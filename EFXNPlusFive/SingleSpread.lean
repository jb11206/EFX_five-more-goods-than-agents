import EFXNPlusFive.SingleTwoCross
import EFXNPlusFive.ExchangeMarket
import EFXNPlusFive.HighStationary

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous.Single
open Finset Quartet ProtectedStop Exchange
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}

variable {D L : Finset I} {F H : I → ℝ}
  {U V A : I → Finset G} {S Z : Finset G} {σ : Equiv.Perm I}
  {α β : ℝ}

def full (ρ : I) := (univ : Finset I).erase ρ
@[simp] theorem mem_full : a ∈ full ρ ↔ a ≠ ρ := by simp [full]

def spread (B : I → Finset G) (i k j : I) (Y P Q : Finset G) :=
  Function.update (pairBook B k j P Q) i Y

def Buffer (v : I → G → ℝ) (ρ : I) (h : G) (F : I → ℝ) (T : Finset G) :=
  Face v ρ (v ρ h) T ∧ Faces v (full ρ) F T

theorem Buffer.from_guard (gd : Guard v ρ i h F T) (bill : Face v i (F i) T) :
    Buffer v ρ h F T := by
  refine ⟨gd.1,?_⟩
  intro a ad
  by_cases ai : a = i
  · exact ai.symm ▸ bill
  exact gd.2 _ (mem_rows.mpr ⟨mem_full.mp ad,ai⟩)

theorem Buffer.min (p : Buffer v ρ h F T) (q : Buffer v ρ h H T) :
    Buffer v ρ h (fun a => min (F a) (H a)) T :=
  ⟨p.1,fun a ad => (p.2 a ad).inf (q.2 a ad)⟩

theorem spread_k (ik : i ≠ k) (kj : k ≠ j) : spread B i k j Y P Q k = P := by
  simp [spread,ik.symm,kj]

theorem spread_change (ik : i ≠ k) (kj : k ≠ j)
    (sale : Sold v D F (spread B i k j Y P Q))
    (nn : ∀ i g, 0 ≤ v i g) (sub : P ⊆ T) :
    Sold v D F (spread B i k j Y T Q) := by
  apply (Sold.upgrade sale k T (fun a => by rw [spread_k ik kj]; exact v_mono v nn a sub)).agree
  intro a _
  by_cases ak : a = k
  · rw [ak,spread_k ik kj,Function.update_self]
  rw [Function.update_of_ne ak]
  by_cases ai : a = i
  · simp [spread,ai]
  rw [spread,spread,Function.update_of_ne ai,Function.update_of_ne ai]
  by_cases aj : a = j <;> simp [pairBook,ak,aj]

theorem spread_splice (kd : k ∈ D) (ik : i ≠ k) (kj : k ≠ j)
    (sale : Sold v D F (spread B i k j Y P Q))
    (low : Sold v D H (spread B i k j Y T Q)) :
    Sold v D (splicePrice v F H T) (spread B i k j Y T Q) := by
  refine splice_price sale low kd ?_ (spread_k ik kj)
  intro a _ ak
  by_cases ai : a = i
  · simp [spread,ai]
  rw [spread,spread,Function.update_of_ne ai,Function.update_of_ne ai]
  by_cases aj : a = j <;> simp [pairBook,ak,aj]


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem complete (sale : Sold v (full ρ) F (spread B i k j Y P Q))
    (stock : Stock3 B i k j c d Y P Q)
    (yy : Buffer v ρ h F Y) (pp : Buffer v ρ h F P) (qq : Buffer v ρ h F Q) : False := by
  obtain ⟨σ,fix,pay⟩ := sale
  let A := spread B i k j Y P Q
  have rr : A (σ ρ) = {h} := by
    rw [fix ρ (by simp)]
    simp [A,spread,pairBook,s.inr.symm,s.knr.symm,s.jnr.symm,s.deck.fix]
  apply s.no
  refine finish v (A ∘ σ) ?_ ?_
  · intro g
    rw [count_perm]
    have α := count_up B k P g
    have β := count_up (Function.update B k P) j Q g
    have γ := count_up (pairBook B k j P Q) i Y g
    rw [Function.update_of_ne s.kj.symm] at β
    rw [pair_other s.ik s.ij] at γ
    unfold pairBook at γ
    unfold A spread pairBook
    have := stock g
    have := s.deck.stock g
    omega
  intro a t g hg
  simp only [Function.comp_apply] at hg ⊢
  have use {Z : Finset G} (buf : Buffer v ρ h F Z) (eq : A (σ t) = Z) :
      value v a ((A (σ t)).erase g) ≤ value v a (A (σ a)) := by
    rw [eq] at hg ⊢
    by_cases ar : a = ρ
    · rw [ar,rr,v_one]; exact buf.1 _ hg
    exact (buf.2 a (mem_full.mpr ar) _ hg).trans (pay _ (mem_full.mpr ar))
  by_cases yi : σ t = i
  · exact use yy (by simp [A,spread,yi])
  by_cases pk : σ t = k
  · exact use pp (by rw [pk]; exact spread_k s.ik s.kj)
  by_cases qj : σ t = j
  · exact use qq (by simp [A,spread,qj,s.ij.symm])
  have eq : A (σ t) = B (σ t) := by simp [A,spread,pairBook,yi,pk,qj]
  obtain ⟨q,one⟩ : ∃ q, B (σ t) = {q} := by
    by_cases tr : σ t = ρ
    · exact ⟨h,by rw [tr,s.deck.fix]⟩
    obtain ⟨q,_,one⟩ := s.bare (mem_rows.mpr ⟨tr,yi⟩) pk qj
    exact ⟨q,one⟩
  rw [eq,one] at hg ⊢
  exact Face.one (aggregate s.nn _ _) q _ hg

theorem in_cone (path : Walk (Edge v ρ B) i a) :
    a ≠ ρ ∧ a ≠ k ∧ a ≠ j :=
  ⟨walk_away path s.inr,fun e => s.ik (source_only s.srcK.2.1 (e ▸ path)),
    fun e => s.ij (source_only s.srcJ.2.1 (e ▸ path))⟩

/-- The market excludes the i cone from its two active articles. The
cone therefore closes under a real permutation, and its whole inventory
can be reset to the old labels before activating the extra i path.

The hypotheses concern the original comparison on the cone, not the
prices away from it. In particular j may have lost its old price. -/
theorem enter (sale : Sold v (rows ρ i) F (pairBook B k j P Q))
    (kp : P = B k ∨ (Novel B ρ i P ∧ ¬Via v ρ B i P))
    (jq : Q = B j ∨ (Novel B ρ i Q ∧ ¬Via v ρ B i Q))
    (floor : ∀ a, Walk (Edge v ρ B) i a → old v B a ≤ F a)
    (outside : ∀ a ∈ rows ρ i, H a ≤ F a)
    (path : Walk (Edge v ρ B) i t) (win : H t ≤ value v t Y)
    (cheap : ∀ a, Walk (Edge v ρ B) i a → a ≠ t → H a ≤ old v B a) :
    Sold v (full ρ) H (spread B i k j Y P Q) := by
  let D := rows ρ i
  let L := zone v ρ B i D
  have sub : L ⊆ D := zone_sub _ _ _ _ _
  obtain ⟨σ,fix,pay⟩ := sale
  have maps (a : I) (al : a ∈ L) : σ a ∈ L := by
    obtain ⟨ad,ia⟩ := mem_zone.mp al
    have le := (floor a ia).trans (pay _ ad)
    have loc : pairBook B k j P Q (σ a) = B (σ a) := by
      have good : pairBook B k j P Q (σ a) = B (σ a) ∨
          (Novel B ρ i (pairBook B k j P Q (σ a)) ∧ ¬Via v ρ B i (pairBook B k j P Q (σ a))) := by
        by_cases ak : σ a = k
        · rw [ak,pair_at_k s.kj]; exact kp
        by_cases aj : σ a = j
        · rw [aj,pair_at_j]; exact jq
        exact Or.inl (pair_other ak aj)
      rcases good with eq|⟨nov,miss⟩
      · exact eq
      exact False.elim (miss ⟨a,⟨(mem_rows.mp ad).1,
        lt_of_le_of_ne le (fun he => nov _ ad (s.gen _ he))⟩,ia⟩)
    rw [loc] at le
    refine mem_zone.mpr ⟨fix.mem ad,?_⟩
    rcases le.eq_or_lt with he|lt
    · have same := s.gen a he
      obtain ⟨g,ga⟩ : (B a).Nonempty := by
        rcases s.deck.form a (mem_rows.mp ad).1 with ⟨q,_,eq⟩|pair
        · simp [eq]
        exact card_pos.mp (by rw [pair.1]; decide)
      have id := s.deck.distinct ga (show g ∈ B (σ a) from same ▸ ga)
      exact id ▸ ia
    exact ia.tail ⟨(mem_rows.mp ad).1,(mem_rows.mp (fix.mem ad)).1,lt⟩
  have outer : Sold v (D \ L) H (spread B i k j Y P Q) := by
    refine ((Sold.split fix pay sub maps).2.mono
      (fun _ ad => outside _ (mem_sdiff.mp ad).1)).agree ?_
    intro a ad
    exact Function.update_of_ne (mem_rows.mp (mem_sdiff.mp ad).1).2 _ _
  have member (a : I) (ia : Walk (Edge v ρ B) i a) : a ∈ insert i L := by
    by_cases ai : a = i
    · simp [ai]
    exact mem_insert_of_mem (mem_zone.mpr ⟨mem_rows.mpr ⟨(s.in_cone ia).1,ai⟩,ia⟩)
  have follows (a : I) (ha : a ∈ insert i L) : Walk (Edge v ρ B) i a := by
    rcases mem_insert.mp ha with rfl|al
    · exact .refl
    exact (mem_zone.mp al).2
  have inner : Sold v (insert i L) H (spread B i k j Y P Q) := by
    obtain ⟨τ,route'⟩ := route s.clear path
    have fixes : Within (insert i L) τ := by
      intro a ad
      by_contra ne
      exact ad (member a (route'.along a ne).1)
    refine ⟨τ,fixes,?_⟩
    intro a ad
    by_cases at' : a = t
    · rw [at',route'.endslot,spread,Function.update_self]; exact win
    have ai : τ a ≠ i := fun e => at' (τ.injective (e.trans route'.endslot.symm))
    have no := s.in_cone (follows _ (fixes.mem ad))
    rw [spread,Function.update_of_ne ai,pair_other no.2.1 no.2.2]
    exact (cheap _ (follows a ad) at').trans (keep_old (route'.loose a at'))
  have dis : Disjoint (insert i L) (D \ L) := by
    apply disjoint_left.mpr
    intro a al ad
    rcases mem_insert.mp al with ai|al
    · exact (mem_rows.mp (mem_sdiff.mp ad).1).2 ai
    exact (mem_sdiff.mp ad).2 al
  have cover : insert i L ∪ D \ L = full ρ := by
    rw [insert_union,union_sdiff_of_subset sub]
    ext a
    simp only [D,mem_insert,mem_rows,mem_full]
    by_cases ai : a = i
    · subst a; simp [s.inr]
    simp [ai]
  have done := inner.join outer dis
  rwa [cover] at done


theorem i_no_debt (dt : Debt v C ρ B h x y b z l T) : ¬Via v ρ B i T := by
  rintro ⟨t,dem,it⟩
  exact dem.2.not_ge ((s.cone dt it).le.trans (s.deck.paid _ _ s.highI.1))

theorem low_in (dt : Debt v C ρ B h x y b z l T) (a : I)
    (ia : Walk (Edge v ρ B) i a) : value v a T ≤ old v B a :=
  (s.cone dt ia).le.trans (s.deck.paid _ _ s.highI.1)

end Arena
end
#print axioms Arena.enter
#print axioms Arena.complete
#print axioms spread_splice
end EFXNPlusFive.Homogeneous.Single
