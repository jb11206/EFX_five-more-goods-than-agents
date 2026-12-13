import EFXNPlusFive.ProtectedReciprocal
import EFXNPlusFive.ProtectedLowRoot

/-! Two low paired roots would demand a forbidden reciprocal pair.
The adjacent arm identities are fixed by per-row genericity, not by
identifying equal-valued physical goods. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet CommonTopRepair

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {ρ a b j : I} {B : I → Finset G}
variable {h c d : G} {p : I → ℕ}

set_option maxHeartbeats 1000000 in
theorem consecutive_not_low (s : Deck v C h ρ B c d)
    (o : Optimal v C h ρ B p) (pr : Priority v C h p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (gen : ∀ i, Function.Injective (value v i))
    (tri : Cycle v ρ B c d a b j) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j) :
    Top v C a h ∨ Top v C b h := by
  classical
  by_contra! lows
  obtain ⟨ha,hb,x,tA,an,pa,reqA⟩ : Mixed v ρ B c a b := (tri false).1
  obtain ⟨_,hj,v',tB,bn,pb,reqB⟩ : Mixed v ρ B c b j := (tri false).2.1
  obtain ⟨_,_,u,tJ,jn,pj,reqJ⟩ : Mixed v ρ B c j a := (tri false).2.2
  obtain ⟨_,_,x',tA',an',pa',reqA'⟩ : Mixed v ρ B d a b := (tri true).1
  obtain ⟨_,_,v'',tB',bn',pb',reqB'⟩ : Mixed v ρ B d b j := (tri true).2.1
  obtain ⟨_,_,u',tJ',jn',pj',reqJ'⟩ : Mixed v ρ B d j a := (tri true).2.2
  obtain ⟨topA,z',uz',aB',bankA⟩ :=
    low_root_bank s.flip o pr nn no hc tri.flip ab aj bj lows.1 jn pj reqJ
  have topA' := low_root_offer_top s o pr nn no hc tri ab aj bj lows.1 jn' pj' reqJ'
  have ueq : u' = u := by
    have h := le_antisymm (topA.2 _ topA'.1) (topA'.2 _ topA.1)
    exact singleton_inj.mp (gen a (by simpa only [v_one] using h))
  subst u'
  obtain ⟨topB,y',xy',bB',bankB⟩ :=
    low_root_bank s.flip o pr nn no hc tri.flip.rotate bj ab.symm aj.symm lows.2 an pa reqA
  have topB' := low_root_offer_top s o pr nn no hc tri.rotate bj ab.symm aj.symm lows.2 an' pa' reqA'
  have xeq : x' = x := by
    have h := le_antisymm (topB.2 _ topB'.1) (topB'.2 _ topB.1)
    exact singleton_inj.mp (gen b (by simpa only [v_one] using h))
  subst x'
  obtain ⟨q,vq,jB⟩ := named_pair hj reqB.1
  have aBguard : Heads v a {x,y',z'} (v a u) := by
    have he : insert z' (B b) = ({x,y',z'} : Finset G) := by
      rw [bB']; ext g; simp only [mem_insert,mem_singleton]; tauto
    intro g hg
    have hp := (bankA b (Or.inl rfl) g (he.symm ▸ hg)).le
    rwa [he] at hp
  have aJguard : Heads v a {v',q,z'} (v a u) := by
    have he : insert z' (B j) = ({v',q,z'} : Finset G) := by
      rw [jB]; ext g; simp only [mem_insert,mem_singleton]; tauto
    intro g hg
    have hp := (bankA j (Or.inr rfl) g (he.symm ▸ hg)).le
    rwa [he] at hp
  have bJguard : Heads v b {v',q,y'} (v b x) := by
    have he : insert y' (B j) = ({v',q,y'} : Finset G) := by
      rw [jB]; ext g; simp only [mem_insert,mem_singleton]; tauto
    intro g hg
    have hp := (bankB j (Or.inl rfl) g (he.symm ▸ hg)).le
    rwa [he] at hp
  have bAguard : Heads v b {u,z',y'} (v b x) := by
    have he : insert y' (B a) = ({u,z',y'} : Finset G) := by
      rw [aB']; ext g; simp only [mem_insert,mem_singleton]; tauto
    intro g hg
    have hp := (bankB a (Or.inr rfl) g (he.symm ▸ hg)).le
    rwa [he] at hp
  obtain ⟨⟨l,ln,hback⟩,_⟩ := cross_need s o pr nn no hc tri ab aj bj
    aB' bB' jB uz' xy' vq topA an bn jn jn' pa pb pj pj' reqA reqB reqJ reqJ' aBguard aJguard
  obtain ⟨_,⟨i,inr,hfore⟩⟩ := cross_need s o pr nn no hc tri.rotate bj ab.symm aj.symm
    bB' jB aB' xy' vq uz' topB bn jn an an' pb pj pa pa' reqB reqJ reqA reqA' bJguard bAguard
  obtain ⟨q',vq',jB'⟩ := named_pair hj reqB'.1
  have fore : value v i (B i) < value v i {u,y'} := by
    simpa [pair_comm] using hfore
  have back : value v l (B l) < value v l {x,z'} := by
    simpa [pair_comm] using hback
  exact reciprocal_not_both s o pr nn no hc tri ab aj bj aB' bB' jB'
    uz' xy' vq' an bn' jn pa pb' pj reqA reqB' reqJ inr ln fore back

#print axioms consecutive_not_low
end EFXNPlusFive.Homogeneous.ProtectedStop
