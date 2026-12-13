import EFXNPlusFive.CommonSmallPanel
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l n o : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d α β γ δ θ : G} {Y : Finset I}


namespace SmallArms

def Corridor (v : I → G → ℝ) (O : I → Finset G) (r j i : I) : Prop :=
  Home v O r i ∧ Home v O i j

/-- Install a ticket through a genuine old suffix. The whole corridor
must still be at the old inventory and exterior all three centres, so shifts
can be composed only when the required old labels remain. -/
theorem Panel.send (L : Panel v O C F p t m A)
    (clear : Clear (Arc v O)) (path : Home v O r j)
    (outside : ∀ i, Corridor v O r j i → i ∉ ({p,t,m} : Finset I))
    (old : ∀ i, Corridor v O r j i → A i = O i)
    (bare : O r = {q}) (qc : q ∉ C) (claim : value v j (O j) ≤ value v j P)
    (pair : P.card = 2) (pc : P ⊆ C) (pf : P ⊆ F) (keep : Q ⊆ F)
    (sep : Disjoint P Q) :
    ∃ B, Panel v O C (insert q Q) p t m B ∧
      ∀ i, ¬ Corridor v O r j i → B i = A i := by
  classical
  obtain ⟨σ,rt⟩ := route clear path
  let B := seated A r P σ
  have cr : Corridor v O r j r := ⟨.refl,path⟩
  have off (i : I) (miss : ¬ Corridor v O r j i) : B i = A i := by
    have fixed : σ i = i := by_contra (fun ne => miss (rt.along _ ne))
    have skip : σ i ≠ r := fun e => miss (fixed ▸ (e.symm ▸ cr))
    exact (seated_off skip).trans (congrArg A fixed)
  have exterior (i : I) (hi : i ∉ ({p,t,m} : Finset I)) : σ i ∉ ({p,t,m} : Finset I) := by
    by_cases fix : σ i = i
    · rwa [fix]
    exact outside (σ i) (rt.along _ (fun e => fix (σ.injective e)))
  have restore (i : I) (hi : i ∉ ({p,t,m} : Finset I)) (ne : σ i ≠ r) (x : G)
      (hx : x ∈ B i) : x ∉ insert q F := by
    have stock : x ∈ A (σ i) := by simpa only [B,seated_off ne] using hx
    refine fun e => (mem_insert.mp e).elim (fun same => ?_) (L.free _ (exterior _ hi) _ stock)
    exact ne (L.unique _ _ (exterior _ hi) (outside r cr) x stock (by rw [old _ cr,bare,same];simp))
  refine ⟨B,⟨?_,?_,?_,?_⟩,off⟩
  · intro i hi
    by_cases ij : i = j
    · subst i; simpa only [B,seated_at rt.endslot] using claim
    have ne : σ i ≠ r := fun e => ij (σ.injective (e.trans rt.endslot.symm))
    rw [show B i = A (σ i) from seated_off ne]
    rcases rt.loose i ij with e|gain
    · rw [e];exact L.gain i hi
    have move : σ i ≠ i := fun e => (lt_irrefl _ (e ▸ gain))
    rw [old _ (rt.along _ (fun e => move (σ.injective e)))]
    exact le_of_lt gain
  · intro i hi
    by_cases hit : σ i = r
    · rw [show B i = P from seated_at hit]
      exact Or.inl ⟨pair,pc⟩
    rw [show B i = A (σ i) from seated_off hit]
    exact L.slot _ (exterior i hi)
  · intro i l hi hl x hx hy
    by_cases e : σ i = r <;> by_cases f : σ l = r
    · exact σ.injective (e.trans f.symm)
    · exact (restore l hl f x hy (mem_insert_of_mem (pf (by simpa only [B,seated_at e] using hx)))).elim
    · exact (restore i hi e x hx (mem_insert_of_mem (pf (by simpa only [B,seated_at f] using hy)))).elim
    exact σ.injective (L.unique _ _ (exterior i hi) (exterior l hl) x
      (by simpa only [B,seated_off e] using hx) (by simpa only [B,seated_off f] using hy))
  intro i hi x hx
  by_cases e : σ i = r
  · have xp : x ∈ P := by simpa only [B,seated_at e] using hx
    exact fun hit => (mem_insert.mp hit).elim (fun eq => qc (eq ▸ pc xp)) (disjoint_left.mp sep xp)
  exact fun hit => restore i hi e x hx (insert_subset_insert q keep hit)

/-- A real X pose may be used directly as the first disjoint pair.
The internal reach graph of its construction is immaterial: the
entire old t cone is physically unchanged. -/
theorem from_pose (s : TwoLow v C rank O p t m h u g) (hm : Home v O t m)
    (pose : Pose v O p t m P (O m) A σ) (sponsor : A p = {z})
    (pair : P.card = 2) (pc : P ⊆ C) (keep : Q ⊆ C) (sep : Disjoint P Q) :
    Panel v O C (insert z Q) p t m A := by
  have info (i : I) (hi : i ∉ ({p,t,m} : Finset I)) :
      A i = P ∧ σ i = p ∨ ∃ q ∉ C, A i = {q} ∧ O (σ i) = {q} := by
    by_cases ip : σ i = p
    · exact Or.inl ⟨pose.left ip,ip⟩
    have it : σ i ≠ t := fun e => hi (by rw [σ.injective (e.trans (pose.frozen.hole).symm)];simp)
    have im : σ i ≠ m := fun e => hi (by rw [σ.injective (e.trans (pose.frozen _ hm).symm)];simp)
    obtain ⟨q,qc,eq⟩ := s.paid.bare (σ i) (by simp [ip,it,im])
    exact Or.inr ⟨q,qc,(pose.aside ip im).trans eq,eq⟩
  have outside : ¬ Home v O t p := fun path => (distinct s.paid).1 (s.psource.no_entry path).symm
  have notp : σ p ≠ p := by
    intro eq
    have n := congrArg Finset.card ((pose.left eq).symm.trans sponsor)
    rw [pair,card_singleton] at n;contradiction
  have old : O (σ p) = {z} :=
    (pose.aside notp (fun eq => pose.frozen.out outside (eq.symm ▸ hm))).symm.trans sponsor
  have zc : z ∉ C := by
    have off : σ p ∉ ({p,t,m} : Finset I) := by
      have tm := pose.frozen.out outside
      simp [notp,show σ p ≠ m from fun e => tm (e.symm ▸ hm),
        show σ p ≠ t from fun e => tm (e.symm ▸ (.refl : Home v O t t))]
    exact fun hc => off (((deck s.paid).where_active _ (show z ∈ O (σ p) by simp [old])).mp hc)
  refine ⟨fun i _ => pose.rise i,?_,?_,?_⟩
  · intro i hi
    rcases info i hi with ⟨eq,_⟩|⟨q,qc,e,_⟩
    · rw [eq];exact Or.inl ⟨pair,pc⟩
    exact Or.inr ⟨q,qc,e⟩
  · intro i j hi hj x hx hy
    apply σ.injective
    rcases info i hi with ⟨eq,ip⟩|⟨q,qc,e,oq⟩ <;>
      rcases info j hj with ⟨eq',jp⟩|⟨d,dc,f,od⟩
    · exact ip.trans jp.symm
    · rw [f,mem_singleton] at hy; exact (dc (hy ▸ pc (eq ▸ hx))).elim
    · rw [e,mem_singleton] at hx; exact (qc (hx ▸ pc (eq' ▸ hy))).elim
    exact s.paid.unique _ _ x (by rwa [oq,←e]) (by rwa [od,←f])
  intro i hi x hx hit
  rcases info i hi with ⟨eq,_⟩|⟨q,qc,e,oq⟩
  · have start : x ∈ P := eq ▸ hx
    exact (mem_insert.mp hit).elim (fun e' => zc (e' ▸ pc start)) (disjoint_left.mp sep start)
  rw [e,mem_singleton] at hx
  rcases mem_insert.mp hit with xz|xf
  · have ip := σ.injective (s.paid.unique (σ i) (σ p) x (by simp [oq,hx]) (by simp [old,xz]))
    exact hi (by simp [ip])
  exact qc (hx ▸ keep xf)

end SmallArms
#print axioms SmallArms.Panel.send
#print axioms SmallArms.from_pose
end EFXNPlusFive.CommonTopMenu
