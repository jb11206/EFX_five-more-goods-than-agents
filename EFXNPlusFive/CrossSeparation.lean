import EFXNPlusFive.CrossCompensation

/-!
# The right cone cannot contain the left root

If it did, it could install U. Any unpaid head of the old right
pair with the spare would then be wanted off the right cone. A bare
source reaching that claimant, together with the U path, is forbidden
by the mobile-label test. The only two possible active sources are
both in the right cone. Consequently all off-vacancy heads would be
paid, allowing either the original append or the compensated shift.
-/

namespace EFXNPlusFive.FreeHole
open Finset Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J K L : Finset G} {P E Z : Finset I}
  {s t r e p q i j k u : I} {N W B X : I → Finset G} {f : I → G} {d x y b : G}
  [DecidableEq G] [DecidableEq I] [Fintype I]

theorem Frame.U_path (a : Frame v C s P N U r E B Z e p q t)
    (n : Inventory C s P N) (generic : ∀ i, Function.Injective (value v i)) :
    Walk (edge v s N) p r ∧ value v r (N r) < value v r U := by
  have hrs := Ne.symm a.distinct
  have hle := a.gain.1 r hrs
  rw [a.persistent] at hle
  have hne : N r ≠ U := by
    intro h
    have hc : U.Nonempty := card_pos.mp (by rw [← a.persistent, a.second.2]; omega)
    obtain ⟨g, hg⟩ := hc
    exact hrs (n.unique r s g (h.symm ▸ hg) (a.sub hg))
  exact ⟨Relation.ReflTransGen.mono (a.link_edge n generic) _ _ a.left,
    lt_of_le_of_ne hle ((generic r).ne hne)⟩

theorem Frame.B_path (a : Frame v C s P N U r E B Z e p q t)
    (n : Inventory C s P N) (generic : ∀ i, Function.Injective (value v i)) :
    Walk (edge v s N) q e ∧ value v e (N e) ≤ value v e (B e) :=
  ⟨Relation.ReflTransGen.mono (a.link_edge n generic) _ _ (a.prefixPath.trans a.suffixPath),
    a.gain.1 e a.es⟩

theorem Frame.far_price (a : Frame v C s P N U r E B Z e p q t)
    (n : Chosen v C W s P N) (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N)
    (quiet : QuietFor v C s (some U))
    (toU : Walk (edge v s N) q u) (gainU : value v u (N u) ≤ value v u U)
    (hi : i ≠ s) (offp : ¬ Walk (edge v s N) p i) (offq : ¬ Walk (edge v s N) q i)
    (hJ : J ⊆ C \ U) (hJ2 : J.card = 2) (hdis : Disjoint J (N p)) :
    value v i J ≤ value v i (N i) := by
  by_contra hn
  obtain ⟨k, src, path⟩ := source_path n.clear i
  have hks : k ≠ s := by
    rcases path.cases_head with h | ⟨_, h, _⟩
    · exact h ▸ hi
    · exact h.1
  have hkp : k ∉ P := by
    rw [a.roots, mem_insert, mem_singleton]
    exact fun h => h.elim (fun h => offp (h ▸ path)) (fun h => offq (h ▸ path))
  have h3 : U.card = 3 := by rw [← a.persistent]; exact a.second.2
  apply quiet.no_two_paths n hv (a.before hf) a.sub h3 a.other hks hkp src path toU offq
    gainU hJ hJ2 _ (lt_of_not_ge hn).le
  intro j hj hjq
  rw [a.roots, mem_insert, mem_singleton] at hj
  rwa [hj.resolve_right hjq]

variable [Fintype G]

theorem Frame.no_right_install (a : Frame v C s P N U r E B Z e p q t)
    (n : Chosen v C W s P N) (hv : ∀ i g, 0 ≤ v i g)
    (hf : Floor v C s N) (hu : Covers v C U s U)
    (hd : N s = insert d U) (hdu : d ∉ U)
    (heads : ∀ j, j ≠ s → ∀ g ∈ insert d (N q),
      value v j ((insert d (N q)).erase g) ≤ value v j (N j))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (path : Walk (edge v s N) q i) (gain : value v i (N i) ≤ value v i U) : False := by
  rcases le_total (value v s U) (value v s (insert d (N q))) with h | h
  · exact no (a.compensate n hv hf hu hd hdu a.other path gain h heads)
  obtain ⟨X, free, cover⟩ := a.placement hv hf n.toInventory hu hd hdu
  apply no
  apply append_free (q := q) hv X.unique free cover X.efx
  rw [offer_off _ (a.qs n.toInventory)]
  intro j g hg
  by_cases hjs : j = s
  · subst j; rw [offer_here]
    exact (value_mono_of_nonnegative v hv s (erase_subset _ _)).trans h
  rw [offer_off _ hjs]
  exact heads _ hjs g hg

theorem Arms.no_qp (a : Arms v C s P N U r E B Z e p q t d x y b L)
    (n : Chosen v C W s P N) (h8 : C.card = 8) (hv : ∀ i g, 0 ≤ v i g)
    (generic : ∀ i, Function.Injective (value v i)) (hf : Floor v C s N)
    (hu : Covers v C U s U) (quiet : QuietFor v C s (some U))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) : ¬ Walk (edge v s N) q p := by
  intro path
  obtain ⟨pr, hU⟩ := a.U_path n.toInventory generic
  have qr := path.trans pr
  apply a.no_right_install n hv hf hu a.original a.fresh _ no qr hU.le
  rw [a.right_pool]
  intro i hi g hg
  have hc : ((insert b L).erase g).card = 2 := by
    rw [card_erase_of_mem hg, card_insert_of_notMem a.bn, a.count]
  by_cases hqi : Walk (edge v s N) q i
  · exact a.descendant n h8 hv hf hqi (erase_subset _ _) hc
  exact a.far_price n hv hf quiet qr hU.le hi (fun h => hqi (path.trans h)) hqi
    ((erase_subset _ _).trans (a.old_three n.toInventory)) hc
    (a.split.symm.mono_left (erase_subset _ _))

theorem Arms.left_paid (a : Arms v C s P N U r E B Z e p q t d x y b L)
    (n : Chosen v C W s P N) (h8 : C.card = 8) (hv : ∀ i g, 0 ≤ v i g)
    (generic : ∀ i, Function.Injective (value v i)) (hf : Floor v C s N)
    (hu : Covers v C U s U) (quiet : QuietFor v C s (some U))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (path : Walk (edge v s N) q i) : value v i (N p) ≤ value v i (N i) := by
  apply le_of_not_gt
  intro hgt
  exact a.no_qp n h8 hv generic hf hu quiet no
    (path.tail ⟨end_ne path (a.qs n.toInventory), a.ps n.toInventory, hgt⟩)

#print axioms Frame.far_price
#print axioms Arms.no_qp
#print axioms Arms.left_paid
end EFXNPlusFive.FreeHole
