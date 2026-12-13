import EFXNPlusFive.CommonHighSupply

/-!
# Atomic repricing [1455]

After a high search that misses J, release an actual reached slot
for the holder of J. That holder was not on the path. Give the
vacant row its costly two-label deletion head from J. The stock
condition applies to the *changed* J slot, not to a hypothetical
price cut on the old slot.
-/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C J K : Finset G} {O F : I → Finset G}
  {h u g x y z : G} {p t m k i j w : I} {rank : I → ℕ} {σ : Equiv.Perm I}
  {Y : I → Prop} {X : Finset I}

structure Reserve (C J : Finset G) (F : I → Finset G) (m j : I) (z x : G) : Prop where
  xc : x ∈ C
  zc : z ∉ C
  inside : J ⊆ C
  size : 2 ≤ J.card ∧ J.card ≤ 3
  start : F m = {z,x}
  ticket : F j = J
  shape : ∀ i, i ≠ j → F i = {z,x} ∨ ((F i).card = 2 ∧ F i ⊆ C) ∨ ∃ q, F i = {q}
  stock : ∀ K ⊆ J, 2 ≤ K.card → Ledger (insert z C) (Function.update F j K)

def Funds (v : I → G → ℝ) (h z : G) (i : I) (U : Finset G) : Prop :=
  v i h ≤ value v i U ∧ v i z ≤ value v i U

namespace Frame
variable (s : Frame v C rank O p t m k h u g)
include s

theorem funded (stock : Reserve C J F m j z x) (pay : Can v h J F m i w) :
    Funds v h z i (F w) := by
  have zx : z ≠ x := fun e => stock.zc (e.symm ▸ stock.xc)
  have heads := pay.2.2
  rw [stock.start] at heads
  exact ⟨pay.1,(atom_le s.trial.nn i (show z ∈ ({z,x} : Finset G).erase x from
    mem_erase.mpr ⟨zx,by simp⟩)).trans (heads x (by simp))⟩

theorem finish_slot (stock : Reserve C J F m j z x) (sub : K ⊆ J) (two : 2 ≤ K.card)
    (σ : Equiv.Perm I)
    (pay : ∀ i, Funds v h z i (Function.update F j K (σ i)))
    (paid : ∀ i, Heads v i K (value v i (Function.update F j K (σ i)))) : False := by
  let D := Function.update F j K
  apply ((stock.stock K sub two).permute σ).finish s.trial.no s.trial.no4
  · intro i l
    obtain ⟨atom,pure⟩ := pay i
    change Heads v i (D (σ l)) (value v i (D (σ i)))
    by_cases eq : σ l = j
    · rw [eq,show D j = K from Function.update_self ..]
      exact paid i
    rw [show D (σ l) = F (σ l) from Function.update_of_ne eq _ _]
    rcases stock.shape _ eq with e|⟨card,inside⟩|⟨q,e⟩
    · rw [e]
      exact pair_heads s.trial.nn pure ((s.highest.best i x stock.xc).trans atom)
    · exact fun y hy => (s.setup.pair_heads_at inside card i y hy).trans atom
    rw [e];exact bare_heads ((s.trial.nn i h).trans atom)
  intro i y hy
  rcases mem_insert.mp hy with e|yc
  · rw [e];exact (pay i).2
  exact (s.highest.best i y yc).trans (pay i).1

theorem no_high (stock : Reserve C J F m j z x) (σ : Equiv.Perm I)
    (pay : ∀ i, Can v h J F m i (σ i)) : False := by
  have same : Function.update F j J = F := by rw [← stock.ticket,Function.update_eq_self]
  exact s.finish_slot stock (Subset.refl J) stock.size.1 σ
    (fun i => by rw [same]; exact s.funded stock (pay i))
    (fun i => by rw [same]; exact (pay i).2.1)

theorem atomic (stock : Reserve C J F m j z x)
    (r : Reach (Can v h J F m) Y m X) (miss : j ∉ X)
    (high : ∃ i ∈ X, h ∈ F i) : False := by
  have nn := s.trial.nn
  have free (i : I) : ∃ w ∈ X, Funds v h z i (F w) ∧ Heads v i (F m) (value v i (F w)) := by
    obtain ⟨l,hl,mem⟩ := high
    obtain ⟨w,hw,best⟩ := exists_max_image X (fun j => value v i (F j)) ⟨_,r.start⟩
    have here : z ∈ F m := by simp [stock.start]
    exact ⟨w,hw,⟨(atom_le nn i mem).trans (best _ hl),
      (atom_le nn i here).trans (best _ r.start)⟩,
      fun y hy => (self_heads nn i _ y hy).trans (best _ r.start)⟩
  obtain ⟨w,hw,pays,cover⟩ := free m
  have lack : ¬ Heads v m J (value v m (F w)) := fun yes =>
    (r.closed w hw m (r.region m r.start) ⟨pays.1,yes,cover⟩).2 rfl
  have jc : J.card = 3 := by
    by_contra ne
    have pair : J.card = 2 := by have := stock.size;omega
    exact lack (fun y hy => (s.setup.pair_heads_at stock.inside pair m y hy).trans pays.1)
  unfold Heads at lack
  push Not at lack
  obtain ⟨y,yj,dear⟩ := lack
  let K := J.erase y
  have ks : K ⊆ J := erase_subset _ _
  have card : K.card = 2 := by rw [show K = J.erase y from rfl,card_erase_of_mem yj,jc]
  have kp : Funds v h z m K := ⟨pays.1.trans dear.le,pays.2.trans dear.le⟩
  obtain ⟨l,hl,price,_⟩ := free j
  obtain ⟨τ,move,paid,fix⟩ := r.paths l hl
  have held := fix j miss
  have jm : j ≠ m := fun e => miss (e.symm ▸ r.start)
  let ρ := (Equiv.swap j m).trans τ
  have fund (i : I) : Funds v h z i (Function.update F j K (ρ i)) := by
    by_cases im : i = m
    · simpa [ρ,im,held] using kp
    by_cases ij : i = j
    · have lj : l ≠ j := fun e => miss (e ▸ hl)
      simpa [ρ,ij,move,lj] using price
    have off : τ i ≠ j := fun e => ij (τ.injective (e.trans held.symm))
    rw [show ρ i = τ i from congrArg τ (Equiv.swap_apply_of_ne_of_ne ij im),
      Function.update_of_ne off]
    exact s.funded stock (paid i im)
  exact s.finish_slot stock ks card.ge ρ fund
    (fun i y hy => (s.setup.pair_heads_at (ks.trans stock.inside) card i y hy).trans (fund i).1)

end Frame
#print axioms Frame.atomic
end EFXNPlusFive.CommonHigh
