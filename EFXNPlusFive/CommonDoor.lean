import EFXNPlusFive.CommonIslandReturn

/-! The old entrance to a one-position island [1013]. We count
actual old labels, not utility types. Any old active path ending
inside meets the unique door and sees the whole island. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A : I → Finset G} {C P H E : Finset G} {rank : I → ℕ}
  {h u g a q r s : G} {p t m i j e k : I} {σ τ : Equiv.Perm I}
  {d e' x y z δ ε : I} {K X Y F : Finset I} {R : I → Prop} {B V : I → Finset G}

namespace Island
variable (S : Island v O A t δ ε K X)
include S

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem side (ord : Order p m (σ δ) (σ ε)) (hi : i ∈ K) (nd : i ≠ δ) :
    σ i ≠ p ∧ σ i ≠ m :=
  ord.other nd (fun e => disjoint_left.mp S.apart hi (e ▸ S.second))

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem entrance (D : Pose v O p t m P H A σ) (ord : Order p m (σ δ) (σ ε)) :
    ∃ d ∈ K, ∀ r, (r = p ∨ r = t ∨ r = m) → ∀ i ∈ K, Home v O r i →
      Home v O r d ∧ Home v O d i := by
  let F := (K.erase δ).image σ
  have bare {j : I} (hj : j ∈ F) :
      j ≠ p ∧ j ≠ t ∧ j ≠ m ∧ j ∈ K ∧ ∀ i, Arrow v O i j → i ∈ K := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    obtain ⟨ne,lk⟩ := mem_erase.mp hl
    obtain ⟨np,nm⟩ := S.side ord lk ne
    have old := D.aside np nm
    have outside := D.frozen.out (S.left_out lk)
    have nt : σ l ≠ t := fun e => outside (e ▸ (.refl : Home v O t t))
    refine ⟨np,nt,nm,S.shut _ lk ne _ outside (by rw [old]),?_⟩
    intro i arc
    exact S.shut _ lk ne i (fun ti => outside (ti.tail arc)) (by rw [old];exact le_of_lt arc)
  have sub : F ⊆ K := fun _ hj => (bare hj).2.2.2.1
  have one : (K \ F).card = 1 := by
    rw [card_sdiff_of_subset sub]
    dsimp [F]
    rw [card_image_of_injective _ σ.injective,card_erase_of_mem S.first]
    have := card_pos.mpr (show K.Nonempty from ⟨_,S.first⟩)
    omega
  obtain ⟨d,hd⟩ := card_eq_one.mp one
  have dk : d ∈ K := (mem_sdiff.mp (show d ∈ K \ F by rw [hd];simp)).1
  have rest {j : I} (jk : j ∈ K) (ne : j ≠ d) : j ∈ F := by
    by_contra miss
    have h' := mem_sdiff.mpr ⟨jk,miss⟩
    rw [hd,mem_singleton] at h'
    exact ne h'
  refine ⟨d,dk,?_⟩
  intro r hr i ik path
  change Walk (Arrow v O) r i at path
  induction path with
  | refl =>
    have eq : r = d := by
      by_contra ne
      obtain ⟨np,nt,nm,_⟩ := bare (rest ik ne)
      exact hr.elim np (fun e => e.elim nt nm)
    rw [eq]
    exact ⟨.refl,.refl⟩
  | @tail j i prev edge ih =>
    by_cases eq : i = d
    · subst i; exact ⟨prev.tail edge,.refl⟩
    obtain ⟨rd,dj⟩ := ih ((bare (rest ik eq)).2.2.2.2 j edge)
    exact ⟨rd,dj.tail edge⟩

theorem in_cone (L : TwoLow v C rank O p t m h u g)
    (D : Pose v O p t m P H A σ) (ord : Order p m (σ δ) (σ ε))
    (hj : j ∈ K) (mj : Home v O m j) (i : I) (hi : i ∈ K) :
    Home v O m i ∧ value v i {h,u} ≤ value v i (O i) := by
  obtain ⟨d,_,through⟩ := S.entrance D ord
  have md := (through m (.inr (.inr rfl)) j hj mj).1
  have di : Home v O d i := by
    rcases L.origins i with pi|ti|mi
    · exact (through p (.inl rfl) i hi pi).2
    · exact (through t (.inr (.inl rfl)) i hi ti).2
    exact (through m (.inr (.inr rfl)) i hi mi).2
  have mi := md.trans di
  rw [← L.topPair]
  exact ⟨mi,le_of_not_gt (fun edge => no_loop L.trial.clear mi edge)⟩

end Island
#print axioms Island.in_cone
end
end EFXNPlusFive.CommonTopMenu
