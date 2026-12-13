import EFXNPlusFive.OneSideRaised

/-!
# Exterior replacement at the raised floor

In a low failure containing D, the exterior has two active packets.
Either one may be retained. Off its holder, all exterior pure labels
can be seated at the raised floor, including the omitted singleton k.
For a subset not seeing k, use the original exterior Hall bound. A
subset seeing k has it in addition to every maintained pure seat.
Thus the replacement uses no assumed price transfer along a moved path.
-/
namespace EFXNPlusFive.OneSide.MobileSide
open Finset Matching PaidFour FreeHole

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C X : Finset G} {k h : G} {s u t b : I}
    {P Z R H D Y : Finset I} {A B : I → Finset G} {f : I → G}

/-- A packet with a genuine active-floor buyer in D. -/
def Support (v : I → G → ℝ) (C : Finset G) (D : Finset I) (X : Finset G) : Prop :=
  ∃ i ∈ D, ∀ g ∈ C, v i g ≤ value v i X

def Bridge (v : I → G → ℝ) (C : Finset G) (D P : Finset I) (A : I → Finset G)
    (X : Finset G) : Prop :=
  ∃ j ∈ P, Support v C D (A j) ∧ ∃ q ∈ P, q ≠ j ∧ Disjoint X (A q)

theorem exterior (a : Mobile v C k s P A) (rank : SideRank v C D f h)
    (hu : univ.biUnion (eligible v C) = univ \ C)
    (hs : s ∈ D) (h1 : (D ∩ P).card = 1)
    (he : (D.erase s \ P).biUnion A = D.biUnion (eligible v C))
    (hlo : ∀ i ∈ D, v i k < v i (f i))
    (hbp : b ∈ P) (hb : b ∉ D) :
    Seats (raised v C (fun i => v i k)) ((univ \ D).erase b)
      ((univ \ C) \ D.biUnion (eligible v C)) := by
  classical
  let K := (univ \ C) \ D.biUnion (eligible v C)
  let N := raised v C (fun i => v i k)
  have hk : k ∈ K := by
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,a.extra⟩,?_⟩
    intro hm
    obtain ⟨i,hi,hel⟩ := mem_biUnion.mp hm
    exact (hlo _ hi).not_ge ((mem_eligible.mp hel).2 _ (rank.tops.mem i))
  have hbo : b ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ _,hb⟩
  apply seats_of_restricted_hall
  · have hcnt := rank.cut.outside_card
    rw [hu] at hcnt
    have := card_erase_add_one hbo
    omega
  intro Y hy
  have hdo (i) (hi : i ∈ Y) : i ∉ D := (mem_sdiff.mp (mem_of_mem_erase (hy hi))).2
  have hys (i) (hi : i ∈ Y) : i ≠ s := fun e => hdo i hi (e.symm ▸ hs)
  by_cases hv : k ∈ Y.biUnion (eligible v C)
  · have hkm : k ∈ Y.biUnion N ∩ K := by
      obtain ⟨i,hi,hel⟩ := mem_biUnion.mp hv
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,mem_raised.mpr ⟨hel,le_rfl⟩⟩,hk⟩
    have hn : (Y \ P).biUnion A ⊆ (Y.biUnion N ∩ K).erase k := by
      intro g hg
      obtain ⟨i,hi,hgi⟩ := mem_biUnion.mp hg
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hi
      obtain ⟨x,hx,hx'⟩ := a.bare i hn
      rw [hx',mem_singleton] at hgi
      subst g
      have hit := hys i hy
      have hkn : x ≠ k := fun eq => a.no_k hit (by rw [hx',eq]; exact mem_singleton_self _)
      have hxc : x ∉ D.biUnion (eligible v C) := by
        rw [← he]
        intro hm
        obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hm
        have hjD := mem_of_mem_erase (mem_sdiff.mp hj).1
        have hji := a.unique j i x hxj (by rw [hx']; exact mem_singleton_self _)
        exact hdo i hy (hji ▸ hjD)
      have hel : x ∈ eligible v C i :=
        mem_eligible.mpr ⟨hx,fun g hg => by simpa [hx',value] using (a.paid _ hit).1.1 g hg⟩
      have hkx : v i k ≤ v i x := by simpa [hx',value] using (a.paid _ hit).1.2
      exact mem_erase.mpr ⟨hkn,mem_inter.mpr
        ⟨mem_biUnion.mpr ⟨i,hy,mem_raised.mpr ⟨hel,hkx⟩⟩,
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,hxc⟩⟩⟩
    have hcard : ((Y \ P).biUnion A).card = (Y \ P).card := by
      rw [card_biUnion (a.disjoint _),sum_eq_card_nsmul (b := 1)]
      · simp
      · intro j hj
        obtain ⟨x,_,hx⟩ := a.bare _ (mem_sdiff.mp hj).2
        rw [hx,card_singleton]
    have hP : Y ∩ P ⊆ (P \ D).erase b := by
      intro j hj
      obtain ⟨hyj,hp⟩ := mem_inter.mp hj
      exact mem_erase.mpr ⟨(mem_erase.mp (hy hyj)).1,mem_sdiff.mpr ⟨hp,hdo _ hyj⟩⟩
    have hc := card_sdiff_add_card_inter P D
    rw [inter_comm] at hc
    have hb1 := card_erase_add_one (show b ∈ P \ D from mem_sdiff.mpr ⟨hbp,hb⟩)
    have ht := a.three
    have h2 := card_le_card hP
    have h3 := card_le_card hn
    have h4 := card_sdiff_add_card_inter Y P
    have h5 := card_erase_add_one hkm
    change Y.card ≤ (Y.biUnion N ∩ K).card
    omega
  · have hpro : Y ⊂ univ \ D :=
      ⟨hy.trans (erase_subset _ _),fun hu => (subset_erase.mp hy).2 (hu hbo)⟩
    apply le_trans (rank.cut.outer _ hpro)
    apply card_le_card
    intro g hg
    obtain ⟨hel,hn⟩ := mem_sdiff.mp hg
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hel
    have hm : v i k ≤ v i g := by
      apply le_of_not_gt
      intro h
      exact hv (mem_biUnion.mpr ⟨i,hi,mem_eligible.mpr
        ⟨a.extra,fun x hx => ((mem_eligible.mp he).2 x hx).trans h.le⟩⟩)
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,mem_raised.mpr ⟨he,hm⟩⟩,
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_eligible.mp he).1⟩,hn⟩⟩

/-- The actual packet with support in D consumes its sole occupied
active seat. The separate packet disjoint from X is therefore exterior.
It may be the contracted triple head or the unchanged extra pair. -/
theorem bridge_exit (a : Mobile v C k s P A) (rank : SideRank v C D f h)
    (hu : univ.biUnion (eligible v C) = univ \ C)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' B', PaidFour v C' P' B')
    (hp : ∀ i ∈ P, (A i).card = 2)
    (ha : t ∈ D) (hx : FundedPair v C t X) (hh : h ∉ X)
    (bridge : Bridge v C D P A X) : False := by
  have hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k := by
    have hk : k ∈ univ.biUnion (eligible v C) := by
      rw [hu]
      exact mem_sdiff.mpr ⟨mem_univ _,a.extra⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hk
    exact ⟨i,(mem_eligible.mp hi).2⟩
  obtain ⟨Z,z⟩ := a.shut hv h8 no no4
  have h7 : (P.biUnion A).card ≤ 7 := by
    rw [card_biUnion (a.disjoint P),sum_eq_card_nsmul hp,a.three]
    simp
  obtain ⟨hd,low⟩ := localize a rank hv h8 h7 no no4 z (fun i _ hi => hp i hi)
  obtain ⟨hs,h1,heq,he⟩ := located a rank hw z.1 low hd
  obtain ⟨j,hj,⟨i,hi,hsup⟩,b,hbp,hbj,hxb⟩ := bridge
  have hjz : j ∈ Z :=
    by_contra (fun hn => (low.reject i (hd hi) j hn).not_ge (hsup _ (rank.tops.mem i)))
  have hzin : (Z ∩ P).card = 1 := by rw [heq,h1]
  have hbz : b ∉ Z := fun hb =>
    hbj (card_le_one_iff.mp hzin.le (mem_inter.mpr ⟨hb,hbp⟩) (mem_inter.mpr ⟨hjz,hj⟩))
  have hb : b ∉ D := fun h => hbz (hd h)
  have hnb : h ∉ A b := by
    intro hm
    have hle : v i (f i) ≤ value v i (A b) := by
      rw [rank.cut.top i hi]
      exact single_le_sum (fun x _ => hv i x) hm
    exact (low.reject _ (hd hi) b hbz).not_ge hle
  have hlo (i) (hi : i ∈ D) := low.cheap i (hd hi)
  have hpay := (a.paid b (fun e => hb (e.symm ▸ hs))).1
  exact no4 (rank.cut.promote rank.tops hu hv h8 a.extra hlo ha hb hx
    ⟨hp b hbp,(a.active b hbp).2,hpay.1⟩ hh hnb hxb hpay.2
    (exterior a rank hu hs h1 he hlo hbp hb))

#print axioms exterior
#print axioms bridge_exit
end EFXNPlusFive.OneSide.MobileSide
