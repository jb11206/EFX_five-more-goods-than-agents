import EFXNPlusFive.ProtectedThree

/-! Priced rotating returns with an explicit sufficient floor.
An endpoint may lose true utility if it still pays every relevant
physical deletion head. -/
namespace EFXNPlusFive.Homogeneous
open Finset Quartet

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ a b r t u w : I} {B : I → Finset G} {h c d : G}

theorem floor_enact (T : I → Finset G) (p : Equiv.Perm I) (F : I → ℝ)
    (inv : ∀ x, count T x = 1)
    (paid : ∀ i, F i ≤ value v i (T (p i)))
    (heads : ∀ j, Safe v F (T j)) : ∃ a : OwnerMap I G, IsEFX v a := by
  refine finish v (T ∘ p) (fun x => by rw [count_perm]; exact inv x) ?_
  intro i j x hx
  exact (heads (p j) i x hx).trans (paid i)

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem safe_packet_floor (nn : ∀ i g, 0 ≤ v i g) (hh : h ∈ C)
    {F : I → ℝ} (floor : ∀ i g, g ∈ C → v i g ≤ F i)
    {T : Finset G} (pkt : Packet C T) : Safe v F T := by
  rcases pkt with ⟨q,_,rfl⟩|⟨two,sub⟩
  · intro i g hg
    rw [mem_singleton] at hg
    rw [hg,erase_singleton]
    simpa [value] using (nn i h).trans (floor i h hh)
  · obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp two
    exact safe_two xy (fun i => floor i x (sub (by simp))) (fun i => floor i y (sub (by simp)))

theorem Deck.fill3_floor (s : Deck v C h ρ B c d) (nn : ∀ i g, 0 ≤ v i g)
    (clr : Clear (Edge v ρ B))
    (an : a ≠ ρ) (bn : b ≠ ρ) (rn : r ≠ ρ)
    (tn : t ≠ ρ) (un : u ≠ ρ) (wn : w ≠ ρ)
    (at' : Walk (Edge v ρ B) a t) (bu : Walk (Edge v ρ B) b u) (rw' : Walk (Edge v ρ B) r w)
    (sab : Separated (Edge v ρ B) a t b u) (sar : Separated (Edge v ρ B) a t r w)
    (sbr : Separated (Edge v ρ B) b u r w)
    {R P Q Y : Finset G} (F : I → ℝ)
    (hfloor : ∀ i g, g ∈ C → v i g ≤ F i)
    (hold : ∀ i, i ≠ ρ → F i ≤ value v i (B i))
    (hr : F ρ ≤ value v ρ R)
    (wp : F t ≤ value v t P) (wq : F u ≤ value v u Q)
    (wy : F w ≤ value v w Y)
    (balance : ∀ x, mark R x + mark P x + mark Q x + mark Y x =
      bit h x + mark (B a) x + mark (B b) x + mark (B r) x + bit c x + bit d x)
    (headR : Safe v F R) (headP : Safe v F P)
    (headQ : Safe v F Q) (headY : Safe v F Y) :
    ∃ A : OwnerMap I G, IsEFX v A := by
  obtain ⟨σ,pt,pu,pw,step⟩ := join3 clr at' bu rw' sab sar sbr
  have fix := (step ρ tn.symm un.symm wn.symm).resolve_right (fun e => e.1 rfl)
  have ab := sab.start at' bu
  have ar := sar.start at' rw'
  have br := sbr.start bu rw'
  let L := Function.update B a P
  let J := Function.update L b Q
  let M := Function.update J r Y
  let T := Function.update M ρ R
  apply floor_enact T σ F
  · intro x
    have c₁ := count_up B a P x
    have c₂ := count_up L b Q x
    have c₃ := count_up J r Y x
    have c₄ := count_up M ρ R x
    change count L x + _ = _ at c₁
    change count J x + _ = _ at c₂
    change count M x + _ = _ at c₃
    change count T x + _ = _ at c₄
    have lb : L b = B b := by simp [L,ab.symm]
    have jr : J r = B r := by simp [J,L,br.symm,ar.symm]
    have mρ : M ρ = {h} := by simp [M,J,L,an.symm,bn.symm,rn.symm,s.fix]
    rw [lb] at c₂
    rw [jr] at c₃
    rw [mρ,mark_one] at c₄
    have := s.stock x
    have := balance x
    omega
  · intro i
    by_cases e : i = ρ
    · subst i; simpa [T,fix] using hr
    have e' : σ i ≠ ρ := fun h' => e (σ.injective (h'.trans fix.symm))
    simp only [T,Function.update_of_ne e']
    by_cases it : i = t
    · subst i; simpa [M,J,L,pt,ab,ar] using wp
    by_cases iu : i = u
    · subst i; simpa [M,J,pu,br] using wq
    by_cases iw : i = w
    · subst i; simpa [M,pw] using wy
    have na : σ i ≠ a := fun h' => it (σ.injective (h'.trans pt.symm))
    have nb : σ i ≠ b := fun h' => iu (σ.injective (h'.trans pu.symm))
    have nr : σ i ≠ r := fun h' => iw (σ.injective (h'.trans pw.symm))
    simpa [M,J,L,na,nb,nr] using (hold i e).trans (noLoss (step i it iu iw))
  · intro i
    by_cases e : i = ρ
    · subst i; simpa [T] using headR
    by_cases ia : i = a
    · subst i; simpa [T,M,J,L,an,ab,ar] using headP
    by_cases ib : i = b
    · subst i; simpa [T,M,J,bn,br] using headQ
    by_cases ir : i = r
    · subst i; simpa [T,M,rn] using headY
    simpa [T,M,J,L,e,ia,ib,ir] using safe_packet_floor nn s.peak.1 hfloor (s.form i e)

#print axioms Deck.fill3_floor
end EFXNPlusFive.Homogeneous
