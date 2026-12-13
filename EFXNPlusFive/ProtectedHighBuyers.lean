import EFXNPlusFive.ProtectedLastBuyer

/-! All actual paired-origin mixed buyers are high on a live triangle.
Bare origins are excluded only afterwards, by the good-active return. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {ρ a b j : I} {B : I → Finset G}
variable {h c d : G} {p : I → ℕ}

def Cycle (v : I → G → ℝ) (ρ : I) (B : I → Finset G)
    (c d : G) (a b j : I) : Prop :=
  ∀ k : Bool, Mixed v ρ B (if k then d else c) a b ∧
    Mixed v ρ B (if k then d else c) b j ∧ Mixed v ρ B (if k then d else c) j a

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem Cycle.flip (tri : Cycle v ρ B c d a b j) :
    Cycle v ρ B d c a b j := by
  intro k
  cases k
  · exact tri true
  · exact tri false

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem Cycle.rotate (tri : Cycle v ρ B c d a b j) :
    Cycle v ρ B c d b j a :=
  fun k => ⟨(tri k).2.1,(tri k).2.2,(tri k).1⟩

theorem cycle_sources (s : Deck v C h ρ B c d) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j)
    (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j) :
    sources v ρ B = {a,b,j} := by
  classical
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_sources.mpr (tri false).1.1)
      (insert_subset (mem_sources.mpr (tri false).2.1.1)
        (singleton_subset_iff.mpr (mem_sources.mpr (tri false).2.2.1)))
  · have h3 : ({a,b,j} : Finset I).card = 3 := by simp [ab,aj,bj]
    rw [h3]
    exact count_sources s hc

theorem generic_latest_high (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j)
    (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    {r q t : I} {x : G}
    (rs : PairSource v ρ B r) (qs : PairSource v ρ B q) (tn : t ≠ ρ)
    (path : Walk (Edge v ρ B) r t) (rq : Request v B c x q t)
    (maxd : ∀ src dest buyer arm, PairSource v ρ B src →
      PairSource v ρ B dest → buyer ≠ ρ → Walk (Edge v ρ B) src buyer →
      Request v B d arm dest buyer → p buyer ≤ p t) : Top v C t h := by
  let E (k : Bool) := Mixed v ρ B (if k then d else c)
  have he : TwoColour (sources v ρ B) E := two_colour s o hc
  have hd := mem_sources.mpr qs
  rw [cycle_sources s hc tri ab aj bj,mem_insert,mem_insert,mem_singleton] at hd
  have e : E false r q := ⟨rs,qs,x,t,tn,path,rq⟩
  have ha := (tri false).1.1
  have hb := (tri false).2.1.1
  have hj := (tri false).2.2.1
  rcases hd with heq | heq | heq
  · subst q
    have o' (k : Bool) : E k j a ∧ E k b j ∧ E k a b :=
      ⟨(tri k).2.2,(tri k).2.1,(tri k).1⟩
    have hr := only_origin he o' false e
    subst r
    exact latest_high s o pr nn no hc hj ha hb aj.symm bj.symm ab tn path rq maxd
      (tri := tri.rotate.rotate)
  · subst q
    have o' (k : Bool) : E k a b ∧ E k j a ∧ E k b j :=
      ⟨(tri k).1,(tri k).2.2,(tri k).2.1⟩
    have hr := only_origin he o' false e
    subst r
    exact latest_high s o pr nn no hc ha hb hj ab aj bj tri tn path rq maxd
  · subst q
    have o' (k : Bool) : E k b j ∧ E k a b ∧ E k j a :=
      ⟨(tri k).2.1,(tri k).1,(tri k).2.2⟩
    have hr := only_origin he o' false e
    subst r
    exact latest_high s o pr nn no hc hb hj ha bj ab.symm aj.symm tri.rotate tn path rq maxd

/-- Choose the actual latest paired-origin buyer over both colours.
The high-first order then excludes a low paired-origin buyer anywhere. -/
theorem high_buyers (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j)
    (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    (k : Bool) {src dest t : I} {arm : G} (hs : PairSource v ρ B src)
    (hd : PairSource v ρ B dest) (tn : t ≠ ρ) (path : Walk (Edge v ρ B) src t)
    (req : Request v B (if k then d else c) arm dest t) : Top v C t h := by
  classical
  let S : Finset I := univ.filter fun i =>
    ∃ (k : Bool) (r q : I) (x : G), PairSource v ρ B r ∧ PairSource v ρ B q ∧
      i ≠ ρ ∧ Walk (Edge v ρ B) r i ∧ Request v B (if k then d else c) x q i
  have hm : t ∈ S := mem_filter.mpr ⟨mem_univ _, k,src,dest,arm,hs,hd,tn,path,req⟩
  obtain ⟨u,hu,hmax⟩ := exists_max_image S p ⟨t,hm⟩
  obtain ⟨col,a',b',x,ha',hb',un,pu,ru⟩ := (mem_filter.mp hu).2
  have hU : Top v C u h := by
    cases col
    · refine generic_latest_high s o pr nn no hc tri ab aj bj ha' hb' un pu ru ?_
      intro r q i g rs qs inr path req
      exact hmax _ (mem_filter.mpr ⟨mem_univ _,true,r,q,g,rs,qs,inr,path,req⟩)
    · refine generic_latest_high s.flip o pr nn no hc tri.flip ab aj bj ha' hb' un pu ru ?_
      intro r q i g rs qs inr path req
      exact hmax _ (mem_filter.mpr ⟨mem_univ _,false,r,q,g,rs,qs,inr,path,req⟩)
  by_contra hn
  exact (not_lt_of_ge (hmax t hm)) (pr.high u t hU hn)

/-- Both spare colours have an actual good outgoing request at every
paired source in a live triangle. The companion claimant is high. -/
theorem good_all_sources (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    (k : Bool) {r : I} (rs : PairSource v ρ B r) :
    Good v ρ B h (if k then d else c) r := by
  let pad := if k then d else c
  have hm := mem_sources.mpr rs
  rw [cycle_sources s hc tri ab aj bj,mem_insert,mem_insert,mem_singleton] at hm
  have ex : ∃ dest, Mixed v ρ B pad r dest := by
    rcases hm with h | h | h
    · subst r; exact ⟨b,(tri k).1⟩
    · subst r; exact ⟨j,(tri k).2.1⟩
    · subst r; exact ⟨a,(tri k).2.2⟩
  obtain ⟨q,_,qs,x,t,tn,path,req⟩ := ex
  have ht := high_buyers s o pr nn no hc tri ab aj bj k rs qs tn path req
  obtain ⟨y,xy,eq⟩ := named_pair qs req.1
  have xC := (s.pair_info qs.1 eq xy).1
  exact Or.inr ⟨q,x,t,qs,tn,path,req,Or.inl (ht.2 x xC)⟩

/-- Every actual mixed buyer on c is bare and high, not merely the
selected example along each paired-source path. No bare source has a
path to this buyer. The d version is obtained by flipping the deck. -/
theorem actual_high_bare (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    {q t : I} {x : G} (qs : PairSource v ρ B q) (tn : t ≠ ρ)
    (req : Request v B c x q t) :
    Top v C t h ∧ (∃ g, g ∉ C ∧ B t = {g}) ∧
      ∀ r g, r ≠ ρ → Source v ρ B r → B r = {g} → g ∉ C → ¬ Walk (Edge v ρ B) r t := by
  have gd : Good v ρ B h d q := good_all_sources s o pr nn no hc tri ab aj bj true qs
  have nobare (r : I) (g : G) (rn : r ≠ ρ) (src : Source v ρ B r)
      (eq : B r = {g}) (gn : g ∉ C) : ¬Walk (Edge v ρ B) r t :=
    fun w => good_blocks_bare s o nn no rn src eq gn qs tn w req gd
  obtain ⟨r,rn,src,path⟩ := ordinary_origin (o.clear s) tn
  have rs : PairSource v ρ B r := by
    rcases s.form r rn with ⟨g,gn,eq⟩ | hh
    · exact (nobare r g rn src eq gn path).elim
    · exact ⟨rn,src,hh.1⟩
  have ht := high_buyers s o pr nn no hc tri ab aj bj false rs qs tn path req
  refine ⟨ht,?_,nobare⟩
  let E (k : Bool) := Mixed v ρ B (if k then d else c)
  have he : TwoColour (sources v ρ B) E := two_colour s o hc
  have hd := mem_sources.mpr qs
  rw [cycle_sources s hc tri ab aj bj,mem_insert,mem_insert,mem_singleton] at hd
  have ee : E false r q := ⟨rs,qs,x,t,tn,path,req⟩
  have ha := (tri false).1.1
  have hb := (tri false).2.1.1
  have hj := (tri false).2.2.1
  rcases hd with heq | heq | heq
  · subst q
    have o' (k : Bool) : E k j a ∧ E k b j ∧ E k a b :=
      ⟨(tri k).2.2,(tri k).2.1,(tri k).1⟩
    have hr := only_origin he o' false ee
    subst r
    exact triangle_buyer_bare s o hc hj ha hb aj.symm bj.symm ab tn path req
      (tri true).1 (tri false).2.1
  · subst q
    have o' (k : Bool) : E k a b ∧ E k j a ∧ E k b j :=
      ⟨(tri k).1,(tri k).2.2,(tri k).2.1⟩
    have hr := only_origin he o' false ee
    subst r
    exact triangle_buyer_bare s o hc ha hb hj ab aj bj tn path req
      (tri true).2.1 (tri false).2.2
  · subst q
    have o' (k : Bool) : E k b j ∧ E k a b ∧ E k j a :=
      ⟨(tri k).2.1,(tri k).1,(tri k).2.2⟩
    have hr := only_origin he o' false ee
    subst r
    exact triangle_buyer_bare s o hc hb hj ha bj ab.symm aj.symm tn path req
      (tri true).2.2 (tri false).1

#print axioms actual_high_bare
#print axioms high_buyers
end EFXNPlusFive.Homogeneous.ProtectedStop
