import EFXNPlusFive.CommonInnerGDeck
import EFXNPlusFive.CommonInnerGReturn
import EFXNPlusFive.CommonPlainStart

/-! The actual mixed return for the b+u branch. The p slot of an
exterior remount is occupied by a private singleton. Its active pair
and the strict b+u return leave precisely the five named labels open
at p and m. No alternate triple is used on this board. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d : G} {Y : Finset I}

structure BArm (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m k : I) (h u g a b z : G) : Prop
    extends TwoLow v C rank O p t m h u g where
  hm : Home v O t m
  ab : O p = {a,b}
  ne : a ≠ b
  tk : Home v O t k
  bid : value v k (O k) < value v k {b,u}
  zc : z ∉ C
  priv : ∀ j, j ≠ p → v j z ≤ value v j (O j)
  low : value v p (insert g (O t)) < v p h
  bank : ∀ y ∈ O t, Whole v O {b,y}
  rpaid : ∀ i, Home v O t i → ∀ y ∈ O t, value v i (insert g ((O t).erase y)) ≤ value v i (O i)
  gstrict : ∃ i, ∃ x ∈ O t, value v i (O i) < value v i {x,g}

structure BBoard (v : I → G → ℝ) (C F : Finset G) (A B : I → Finset G)
    (p m : I) (Y : Finset I) (z : G) : Prop
    extends FourBank v (insert z C) (insert z F) C Y B p m where
  held : ∀ i, Other p m i → value v i (A i) ≤ value v i (B i)
  all : ∀ x ∉ insert z F, ∃ i, Other p m i ∧ x ∈ B i

namespace BArm
variable (s : BArm v C rank O p t m k h u g a b z)
include s

theorem ap : a ∈ O p := by rw [s.ab];simp
theorem bp : b ∈ O p := by rw [s.ab];simp
theorem ac : a ∈ C := (s.paid.active p (by simp)).2 s.ap
theorem bc : b ∈ C := (s.paid.active p (by simp)).2 s.bp
theorem au : a ≠ u := fun eq => (distinct s.paid).2.1
  (s.paid.unique p m _ s.ap (eq.symm ▸ s.at_u))
theorem bu : b ≠ u := fun eq => (distinct s.paid).2.1
  (s.paid.unique p m _ s.bp (eq.symm ▸ s.at_u))
theorem ah : a ≠ h := fun eq => (distinct s.paid).2.1
  (s.paid.unique p m _ s.ap (eq.symm ▸ s.at_m))
theorem bh : b ≠ h := fun eq => (distinct s.paid).2.1
  (s.paid.unique p m _ s.bp (eq.symm ▸ s.at_m))
theorem at' : a ∉ O t := fun ht => (distinct s.paid).1 (s.paid.unique _ _ _ s.ap ht)
theorem bt : b ∉ O t := fun ht => (distinct s.paid).1 (s.paid.unique _ _ _ s.bp ht)
theorem ht : h ∉ O t := fun ht => (distinct s.paid).2.2 (s.paid.unique _ _ _ ht s.at_m)
theorem ut : u ∉ O t := fun ht => (distinct s.paid).2.2 (s.paid.unique _ _ _ ht s.at_u)
theorem tc : O t ⊆ C := (s.paid.active _ (by simp)).2
theorem gc : g ∈ C := s.spare.mem
theorem gt : g ∉ O t := s.spare.free t
theorem ga : g ≠ a := fun eq => s.spare.free p (eq.symm ▸ s.ap)
theorem gb : g ≠ b := fun eq => s.spare.free p (eq.symm ▸ s.bp)
theorem gu : g ≠ u := fun eq => s.spare.free m (eq.symm ▸ s.at_u)
theorem pout : ¬Home v O t p := fun r => (distinct s.paid).1 (s.psource.no_entry r).symm
theorem bad : ¬HomeMixed v O p t u := fun h' => s.bid.not_ge (h' k s.tk b s.bp)

theorem freestock (yt : y ∈ O t) :
    Parts C {a,y} {b,u} (insert h (insert g ((O t).erase y))) := by
  have ay : a ≠ y := fun e => s.at' (e.symm ▸ yt)
  have by' : b ≠ y := fun e => s.bt (e.symm ▸ yt)
  have uy : u ≠ y := fun e => s.ut (e.symm ▸ yt)
  have hy : h ≠ y := fun e => s.ht (e.symm ▸ yt)
  have gy : g ≠ y := fun e => s.gt (e.symm ▸ yt)
  constructor
  · intro d
    rw [s.pad_parts.cover d,s.ab]
    simp only [mem_insert,mem_singleton,mem_erase]
    by_cases e : d = y
    · subst d; simp [yt]
    tauto
  · intro d hd
    rcases mem_insert.mp hd with e|e
    · rw [e]; simp [s.ne,s.au]
    rw [mem_singleton.mp e]; simp [by'.symm,uy.symm]
  · intro d hd
    rcases mem_insert.mp hd with e|e
    · rw [e]; simp [s.ah,s.ga.symm,s.at']
    rw [mem_singleton.mp e]; simp [hy.symm,gy.symm]
  intro d hd
  rcases mem_insert.mp hd with e|e
  · rw [e]; simp [s.bh,s.gb.symm,s.bt]
  rw [mem_singleton.mp e]; simp [s.hu.symm,s.gu.symm,s.ut]

theorem mounting (po : Pose v O p t m P (O m) A σ) (zp : A p = {z})
    (two : P.card = 2) (part : Parts C P {b,u} F) :
    ∃ B Y, BBoard v C F A B p m Y z ∧
      ∀ i, ¬ Home v O t i → B i = A i := by
  classical
  obtain ⟨pt,pm,tm⟩ := distinct s.paid
  obtain ⟨τ,path⟩ := route s.trial.clear s.tk
  have avoid := (s.mixed_buyer s.bp s.bid).2.1
  have noM : τ m = m := by_contra (fun h => avoid (path.along _ h).2)
  have off (i : I) (hi : ¬ Home v O t i) : τ i = i :=
    by_contra (fun h => hi (path.along _ h).1)
  let ρ := τ.trans σ
  let Z := board O p t m P {b,u} F
  let B := Z ∘ ρ
  have atB (i : I) : B i = Z (σ (τ i)) := rfl
  have actp : Z p = P := by simp [Z,board]
  have actt : Z t = {b,u} := by simp [Z,board,pt.symm]
  have actm : Z m = F := by simp [Z,board,pm.symm,tm.symm]
  have stay (i : I) (out : ¬ Home v O t i) : B i = A i := by
    have ni := po.frozen.out out
    have it : σ i ≠ t := fun e => ni (e.symm ▸ (.refl : Home v O t t))
    have im : σ i ≠ m := fun e => ni (e.symm ▸ s.hm)
    rw [atB,off i out,po.mounts,Function.comp_apply]
    simp only [Z,board,ite_eq_right it,ite_eq_right im]
  have bp : B p = {z} := (stay _ s.pout).trans zp
  have mρ : ρ m = m := by change σ (τ m) = m; rw [noM,po.frozen _ s.hm]
  have bm : B m = F := (congrArg Z mρ).trans actm
  have keep (i : I) (io : Other p m i) : value v i (A i) ≤ value v i (B i) := by
    by_cases hi : Home v O t i
    · rw [po.home i hi,atB]
      by_cases ik : i = k
      · subst i; rw [path.endslot,po.frozen.hole,actt]; exact s.bid.le
      have live : Home v O t (τ i) ∧ value v i (O i) ≤ value v i (O (τ i)) := by
        rcases path.loose i ik with eq | buy
        · rw [eq]; exact ⟨hi,le_rfl⟩
        exact ⟨hi.tail buy,buy.le⟩
      have np : τ i ≠ p := fun h => s.pout (h ▸ live.1)
      have nt : τ i ≠ t := fun h => ik (τ.injective (h.trans path.endslot.symm))
      have nm : τ i ≠ m := fun h => io.2 (τ.injective (h.trans noM.symm))
      rw [po.frozen _ live.1]
      simpa [Z,board,np,nt,nm] using live.2
    rw [stay i hi]
  obtain ⟨cov,uniq⟩ := board_real s.paid part
  have unique (i j : I) (x : G) (hx : x ∈ B i) (hy : x ∈ B j) : i = j :=
    ρ.injective (uniq _ _ x hx hy)
  have cover (x : G) (hx : x ∉ insert z F) : ∃ i, Other p m i ∧ x ∈ B i := by
    obtain ⟨j,hj⟩ := cov x
    have h : x ∈ B (ρ.symm j) := by
      change x ∈ Z (ρ (ρ.symm j)); rw [ρ.apply_symm_apply]; exact hj
    refine ⟨_,⟨?_,?_⟩,h⟩
    · intro e; rw [e,bp] at h; exact hx (mem_insert.mpr (Or.inl (mem_singleton.mp h)))
    intro e; rw [e,bm] at h; exact hx (mem_insert_of_mem h)
  let Y := ({p,t} : Finset I).map ρ.symm.toEmbedding
  have mem (i : I) : i ∈ Y ↔ ρ i = p ∨ ρ i = t := by
    simp only [Y,mem_map,Equiv.toEmbedding_apply,mem_insert,mem_singleton]
    constructor
    · rintro ⟨j,eq,rfl⟩
      rwa [ρ.apply_symm_apply]
    exact fun h => ⟨ρ i,h,ρ.symm_apply_apply _⟩
  have shape (i : I) (hi : i ∈ Y) : (B i).card = 2 ∧ B i ⊆ C := by
    change (Z (ρ i)).card = 2 ∧ Z (ρ i) ⊆ C
    rcases (mem i).mp hi with e|e
    · rw [e,actp]; exact ⟨two,fun x hx => (part.cover x).mpr (Or.inl hx)⟩
    rw [e,actt]; exact ⟨card_pair s.bu,fun x hx => (part.cover x).mpr (Or.inr (Or.inl hx))⟩
  have free (i : I) (io : Other p m i) : Disjoint (B i) (insert z F) := by
    apply disjoint_left.mpr
    intro x hx hf
    rcases mem_insert.mp hf with eq|hm
    · exact io.1 (unique _ _ _ hx (by rw [bp]; exact mem_singleton.mpr eq))
    exact io.2 (unique _ _ _ hx (by rwa [bm]))
  have fc : F ⊆ C := fun x hx => (part.cover x).mpr (Or.inr (Or.inr hx))
  refine ⟨B,Y,⟨⟨pm,?_,?_,?_,?_,?_,?_,fun i j _ _ => unique i j,free,?_⟩,keep,cover⟩,stay⟩
  · intro hp
    have ht := (shape _ hp).1
    rw [bp,card_singleton] at ht; contradiction
  · rw [mem,mρ]; exact not_or_intro pm.symm tm.symm
  · rw [show Y = _ from rfl,card_map,card_pair pt]
  · exact fun i hi => ⟨(shape _ hi).1,(shape _ hi).2.trans (subset_insert _ _)⟩
  · intro i io ni
    have np : ρ i ≠ p := fun e => ni ((mem i).mpr (Or.inl e))
    have nt : ρ i ≠ t := fun e => ni ((mem i).mpr (Or.inr e))
    have nm : ρ i ≠ m := fun e => io.2 (ρ.injective (e.trans mρ.symm))
    obtain ⟨x,xc,old⟩ := s.paid.bare (ρ i) (by simp [np,nt,nm])
    have here : B i = {x} := by
      change Z (ρ i) = {x}; simp [Z,board,np,nt,nm,old]
    have xz : x ≠ z := fun h => disjoint_left.mp (free i io)
      (by rw [here]; exact mem_singleton_self _) (mem_insert.mpr (Or.inl h))
    exact ⟨x,by simp [xz,xc],here⟩
  · intro i io x hx
    have le := (po.rise i).trans (keep i io)
    rcases mem_insert.mp hx with e|hc
    · subst x; exact (s.priv _ io.1).trans le
    exact (s.paid.paid i x hc).trans le
  exact fun x hx => cover x (fun h => hx (insert_subset_insert _ fc h))

end BArm
#print axioms BArm.mounting
end EFXNPlusFive.CommonTopMenu
