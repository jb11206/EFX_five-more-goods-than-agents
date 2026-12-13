import EFXNPlusFive.CrossLanding

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu
open EFXNPlusFive.Quartet (Walk Clear source_path no_loop)

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C U : Finset G} {f : I → G} {W N B R : I → Finset G}
    {s r e p q t α w : I} {P E Z X : Finset I} {d x y b l m z k : G}

namespace Docket
variable (a : Docket v C f W s P N U r E B Z e p q t d x y b l m α X w R z k)
    {i j : I} {c u g : G} {J K D : Finset G}
include a

local notation "S₀" => outerS v C U X
local notation "T₀" => X.biUnion (headS v C U)
local notation "G₀" => jGraph v C S₀ T₀

theorem anchor_bill (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hu : u ∈ U.erase (f α) ∨ u = m) (i : I) :
    value v i {u,b} < v i (f i) := by
  have hs := a.forced_top bd conf
  have sub : ({u,b} : Finset G) ⊆ insert b (insert d (U.erase (f α))) := by
    rcases hu with h|rfl
    · exact insert_subset (mem_insert_of_mem (mem_insert_of_mem h))
        (singleton_subset_iff.mpr (mem_insert_self _ _))
    rw [a.spare_eq bd conf]
    simp [insert_subset_iff]
  exact lt_of_le_of_lt (value_mono_of_nonnegative v a.hv i sub) (a.second_cut bd hs.1 (hs.2 _ a.yY) i)

theorem choose_away (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X) (hi : i ∈ X) :
    ∃ g ∈ U.erase (f α), Away v C U S₀ T₀ X g i := by
  obtain ⟨j,hj,sep⟩ := a.stage.partner hi
  obtain ⟨g,hg,bill⟩ := a.stage.attain j hj
  have pay := a.stage.charge _ hj _ bill
  have ne : g ≠ f α := fun h => a.unsupported bd conf j (h ▸ pay)
  exact ⟨g,mem_erase.mpr ⟨ne,hg⟩,j,hj,sep,pay⟩

/-- A retained Y matching uses a fresh support selected against the
actual second arm. It need not be the support in the menu that led to Y. -/
theorem no_pool {A : I → Finset G} (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (keep : Keeps v X R A) (cur : Freight X S₀ (B s) A) (buy : Buys v X A (B e)) :
    False := by
  obtain ⟨g,hg,off⟩ := a.choose_away bd conf a.arm
  have hu := mem_of_mem_erase hg
  have alt : ∀ i ∈ X, ∃ u ∈ U, Away v C U S₀ T₀ X u i ∧ v i g ≤ v i u := by
    intro i hi
    obtain ⟨u,mem,pay⟩ := a.greater_pole bd conf hg hi
    exact ⟨u,mem_of_mem_erase mem,pay⟩
  obtain ⟨t',inner⟩ := a.stage.inside_back hu (a.exists_pole bd conf hg) alt cur keep
  have hY : (insert g (B s)).erase g = B s := erase_insert (disjoint_left.mp a.stage.sepY hu)
  apply a.stage.back (a.venue a.menu) a.retained a.riseD hu (mem_insert_self _ _)
    keep (by rwa [hY]) buy (by rw [hY];exact a.guarded) (by rw [hY];exact inner)
  intro i hi y' hy'
  rw [a.new_pair,mem_insert,mem_singleton] at hy'
  rcases hy' with h|h
  · subst y'
    exact a.stage.arm_mixed a.secondArm hu off (a.stage.packet.2 a.xD)
      (disjoint_right.mp a.stage.sep a.xD)
      (disjoint_left.mp a.fork.separate (mem_insert_self _ _)) hi
  subst y'
  exact fun hp => (a.anchor_bill bd conf (Or.inl hg) i).not_ge (hp.1 _ (a.mark i))

/-- Offer every ordinary low head and either one or both exceptional
heads. The Y outcome is impossible for any choice of supporter. -/
theorem last_menu (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hg : g ∈ U.erase (f α)) {V : Finset G} (hgV : g ∈ V)
    (sub : V ⊆ ({g,m} : Finset G))
    (cheap : m ∉ V → ∀ i ∉ X, Below v C k i (insert g ((B s).erase m))) :
    m ∈ V ∧ ∃ A, Keeps v X R A ∧ Freight X S₀ ((insert g (B s)).erase m) A ∧
      Buys v X A (B e) := by
  have hu := mem_of_mem_erase hg
  have eq : (insert g (B s)).erase g = B s := erase_insert (disjoint_left.mp a.stage.sepY hu)
  have gm : g ≠ m := fun h => disjoint_left.mp a.stage.sepY hu (h.symm ▸ a.mY)
  have hV := sub.trans (insert_subset_insert g (singleton_subset_iff.mpr a.mY))
  have old (u : G) (h : u ∈ V) (i : I) (hi : i ∉ X) :
      Covers v C ((insert g (B s)).erase u) i (R i) := by
    rcases mem_insert.mp (sub h) with e|e
    · rw [e,eq]; exact a.guarded i hi
    rw [mem_singleton] at e
    rw [e,erase_insert_of_ne gm]
    exact a.replace_paid bd conf hg a.mY hi
  have extra (u : G) (h : u ∈ insert g (B s)) (hn : u ∉ V) (i : I) (hi : i ∉ X) :
      Below v C k i ((insert g (B s)).erase u) := by
    have ne : u ≠ g := fun he => hn (he.symm ▸ hgV)
    rw [erase_insert_of_ne ne.symm]
    by_cases hum : u = m
    · subst u; exact cheap hn i hi
    exact a.ordinary_head bd conf hg ((mem_insert.mp h).resolve_left ne) hum hi
  obtain ⟨u,h,A,keep,cur,buy⟩ := a.stage.front (a.venue a.menu) a.pool_witness hu
    (a.exists_pole bd conf hg) hV (a.quart_heads bd conf hg) old extra
  rcases mem_insert.mp (sub h) with e|e
  · rw [e,eq] at cur
    exact (a.no_pool bd conf keep cur buy).elim
  have he := mem_singleton.mp e
  subst u
  exact ⟨h,A,keep,cur,buy⟩

/-- Any X buyer of the x+m head would force the other class's
exceptional triple below the exterior floor. The corresponding single
offer menu would then have to leave the impossible Y outcome. -/
theorem cross_head (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hi : i ∈ X) (hK : Covers v C U i K) :
    value v i {m,x} ≤ value v i K := by
  by_contra hn
  obtain ⟨g,hg,j,hj,sep,pay⟩ := a.choose_away bd conf hi
  have hu := mem_of_mem_erase hg
  have ng := disjoint_left.mp a.stage.sepY hu
  have gm : g ≠ m := fun h => ng (h.symm ▸ a.mY)
  have gx : g ≠ x := fun h => a.xC hu h.symm
  have xY := disjoint_left.mp a.stage.arms a.xD
  have mx := a.xm.symm
  let V := insert g ((B s).erase m)
  have landed : Landing v C X z k V := by
    have se := a.stage.inlay hu
    have kv : Disjoint ({m,x} : Finset G) V := by
      refine disjoint_insert_left.mpr ⟨?_,disjoint_singleton_left.mpr ?_⟩
      · exact fun h => (mem_insert.mp h).elim (fun e => gm e.symm) (notMem_erase _ _)
      exact fun h => (mem_insert.mp h).elim (fun e => gx e.symm) (fun h => xY (mem_of_mem_erase h))
    have clear := (a.stage.charge _ hi _ hK).up (lt_of_not_ge hn).le
    have kk : ({m,x} : Finset G).card = 2 ∧ ({m,x} : Finset G) ⊆ C :=
      ⟨card_pair mx,insert_subset (a.stage.pool.2 a.mY) (singleton_subset_iff.mpr
        (a.stage.packet.2 a.xD))⟩
    have ku : Disjoint ({m,x} : Finset G) U :=
      disjoint_insert_left.mpr ⟨disjoint_right.mp a.stage.sepY a.mY,
        disjoint_singleton_left.mpr (disjoint_right.mp a.stage.sep a.xD)⟩
    exact a.stage.landing (a.stage.rest_shape hu) kk (a.stage.replacement hu a.mY).2
      (se.2.2.mono_right (insert_subset_insert g (erase_subset _ _))) kv
      (ku.mono_right (erase_subset _ _)) hi hj sep clear pay
  have cheap (t' : I) (ht : t' ∉ X) : Below v C k t' V :=
    landed.triple t' ht _ Subset.rfl (a.stage.replacement hu a.mY).1
      (fun _ h => a.stage.change_inside hu a.mY
        (fun _ h' _ hu' => a.mixed_inside bd conf hg h' hu') h)
  have hm := (a.last_menu bd conf hg (mem_singleton_self g)
    (singleton_subset_iff.mpr (mem_insert_self _ _)) (fun _ => cheap)).1
  exact gm (mem_singleton.mp hm).symm

theorem full_spare_heads (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X)
    (hi : i ∈ X) (hK : Covers v C U i K) :
    ∀ u ∈ insert m (B e), value v i ((insert m (B e)).erase u) ≤ value v i K := by
  have base := a.reject a.hv (a.chamber.sub hi) hK
    (show e ∉ Z.erase s from fun h => a.out (mem_of_mem_erase h))
  apply insert_heads (test := fun D => value v i D ≤ value v i K)
    (disjoint_right.mp a.stage.arms a.mY) a.stage.packet.1 base.le
  intro u hu
  rw [a.new_pair,mem_insert,mem_singleton] at hu
  rcases hu with h|h
  · subst u; exact a.cross_head bd conf hi hK
  subst u
  exact (a.anchor_bill bd conf (Or.inr rfl) i).le.trans (hK.1 _ (a.mark _))

/-- Full genuine-anchor terminal. The last switch holds the original
vacancy s, the supporting seat p, and the same pure receipts fixed
on both sides. The complementary triple's three actual heads have
all been checked, including the new x+m head. -/
theorem genuine (bd : b ≠ d) (conf : Confined v C U S₀ T₀ X) : False := by
  obtain ⟨g,hu,pay⟩ := a.stage.attain p a.chamber.first
  have ne : g ≠ f α := fun h => a.unsupported bd conf p
    (h ▸ a.stage.charge _ a.chamber.first _ pay)
  have hg := mem_erase.mpr ⟨ne,hu⟩
  have gm : g ≠ m := fun h => disjoint_left.mp a.stage.sepY hu (h.symm ▸ a.mY)
  obtain ⟨_,A,keep,cur,buy⟩ := a.last_menu bd conf hg
    (mem_insert_self g ({m} : Finset G)) Subset.rfl
    (fun h => (h (mem_insert_of_mem (mem_singleton_self _))).elim)
  have fit (i : I) (hi : i ∈ X) (K : Finset G) (h : Covers v C U i K) :
      Dual v C (insert m (B e)) ((insert g (B s)).erase m) i K := by
    refine ⟨h.1,a.full_spare_heads bd conf hi h,?_⟩
    rw [erase_insert_of_ne gm]
    exact (floor_bill ((a.stage.charge _ hi _ h).at a.label)
      (a.stage.change_inside hu a.mY
        (fun _ h' _ hu' => a.mixed_inside bd conf hg h' hu') hi)).1.2
  have inner : Berth X T₀ s (U.erase g) (Dual v C (insert m (B e)) ((insert g (B s)).erase m)) :=
    berth_of_seats a.chamber.hole (mem_erase.mpr ⟨a.ps a.choice.toInventory,a.chamber.first⟩)
      a.chamber.active (fit _ a.chamber.first _ pay)
      (fun _ hi _ h => fit _ (mem_of_mem_erase (mem_of_mem_erase hi)) _ (mem_headS.mp h).2)
  exact a.stage.back (a.venue a.menu) a.retained a.riseD hu (mem_insert_of_mem a.mY)
    keep cur buy (by rw [erase_insert_of_ne gm]; exact fun _ hi => a.replace_paid bd conf hg a.mY hi)
    inner (fun _ hi _ h => a.fork.extreme h hi)

#print axioms genuine
end Docket
end EFXNPlusFive.FreeHole
