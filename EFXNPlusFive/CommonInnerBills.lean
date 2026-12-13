import EFXNPlusFive.CommonInnerMarket

/-! Literal paid-price returns for the mixed-market branch. These
returns split the original pair and move its two physical arms;
the shadow right receipt is never part of the finished map. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G}
  {p t m r : I} {rank : I → ℕ} {h u g c e z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem mixed_split_stock (pe : O p = {c,e}) (ne : c ≠ e) :
    let L := ({c,u} : Finset G)
    let R := ({h,e} : Finset G)
    L ⊆ C ∧ R ⊆ C ∧ L.card = 2 ∧ R.card = 2 ∧
      Disjoint L R ∧ Disjoint L (O t) ∧ Disjoint R (O t) ∧
      g ∉ L ∧ g ∉ R ∧ g ∉ O t ∧ L ∪ (O t ∪ R) ∪ {g} = C := by
  have pm := (distinct s.paid).2.1
  have tm := (distinct s.paid).2.2
  have pt := (distinct s.paid).1
  have cp : c ∈ O p := by rw [pe]; simp
  have ep : e ∈ O p := by rw [pe]; simp
  have mm : {h,u} ⊆ C := s.topPair ▸ (s.paid.active m (by simp)).2
  have pp : O p ⊆ C := (s.paid.active p (by simp)).2
  have cc : c ∈ C := pp cp
  have ec : e ∈ C := pp ep
  have uc : u ∈ C := mm (by simp)
  have um : u ∈ O m := by rw [s.topPair]; simp
  have cu : c ≠ u := fun eq => pm (s.paid.unique p m c cp (eq.symm ▸ um))
  have he : h ≠ e := fun eq => pm (s.paid.unique p m e ep (eq ▸ s.at_m))
  have ch : c ≠ h := fun eq => pm (s.paid.unique p m c cp (eq.symm ▸ s.at_m))
  have ue : u ≠ e := fun eq => pm (s.paid.unique p m e ep (eq ▸ um))
  have ct : c ∉ O t := fun h => pt (s.paid.unique p t c cp h)
  have et : e ∉ O t := fun h => pt (s.paid.unique p t e ep h)
  have ut : u ∉ O t := fun h => tm (s.paid.unique t m u h um)
  have ht : h ∉ O t := fun h => tm (s.paid.unique t m _ h s.at_m)
  have gc : g ≠ c := fun eq => s.spare.free p (eq.symm ▸ cp)
  have ge : g ≠ e := fun eq => s.spare.free p (eq.symm ▸ ep)
  have gu : g ≠ u := fun eq => s.spare.free m (eq.symm ▸ um)
  have gh : g ≠ h := s.hg.symm
  refine ⟨by simp [insert_subset,cc,uc],by simp [insert_subset,s.highest.label,ec],
    card_pair cu,card_pair he,?_,?_,?_,by simp [gc,gu],by simp [gh,ge],s.spare.free t,?_⟩
  · apply disjoint_left.mpr
    intro x xl xr
    rcases mem_insert.mp xl with rfl|e'
    · simp [ch,ne] at xr
    rw [mem_singleton.mp e'] at xr
    simp [s.hu.symm,ue] at xr
  · exact disjoint_left.mpr (fun x xl xt =>
      (mem_insert.mp xl).elim (fun eq => ct (eq ▸ xt)) (fun eq => ut (mem_singleton.mp eq ▸ xt)))
  · exact disjoint_left.mpr (fun x xr xt =>
      (mem_insert.mp xr).elim (fun eq => ht (eq ▸ xt)) (fun eq => et (mem_singleton.mp eq ▸ xt)))
  ext y
  rw [s.pad_parts.cover y]
  simp only [pe,mem_union,mem_insert,mem_singleton]
  tauto

end TwoLow
#print axioms TwoLow.mixed_split_stock
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G}
  {p t m r : I} {rank : I → ℕ} {h u g c e z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem lower_home_stock (hm : Home v O t m) (pout : ¬ Home v O t p) :
    homeStock v O t \ O m = (homeStock v O t \ C) ∪ O t := by
  have base := homeStock_exact (t:=t) s.paid
  ext x
  constructor
  · intro hx
    obtain ⟨inHome,out⟩ := mem_sdiff.mp hx
    by_cases txt : x ∈ O t
    · exact mem_union_right _ txt
    apply mem_union_left
    have more : x ∈ homeStock v O t \ (O t ∪ O m) :=
      mem_sdiff.mpr ⟨inHome,fun bad => (mem_union.mp bad).elim txt out⟩
    have rel := homeStock_after_roots s.paid pout hm (Or.inl ⟨rfl,rfl⟩ : Order t m t m)
    rwa [rel] at more
  intro hx
  rcases mem_union.mp hx with bare|ticket
  · exact mem_sdiff.mpr ⟨(mem_sdiff.mp bare).1,fun yes =>
      (mem_sdiff.mp bare).2 ((s.paid.active m (by simp)).2 yes)⟩
  refine mem_sdiff.mpr ⟨(base.image x).mpr ⟨t,.refl,ticket⟩,?_⟩
  intro bad
  exact (distinct s.paid).2.2 (s.paid.unique t m x ticket bad)

end TwoLow
#print axioms TwoLow.lower_home_stock
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G}
  {p t m r : I} {rank : I → ℕ} {h u g c e z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

/-- The cheap-centre bare return: leave the mixed receipt with its
true owner, award h+e at m, and pad the actual old z by g. -/
theorem keep_with_inventory {X Y : Finset G} {b : G}
    (pose : Pose v O p t m X (O m) A σ)
    (hm : Home v O t m) (src : OuterSource v O t A r) (bare : A r = {z}) (zC : z ∉ C)
    (tLow : value v m (O t) ≤ v m h) (floor : v m h ≤ value v m Y) (small : v m z ≤ value v m Y)
    (lc : X ⊆ C) (rc : Y ⊆ C) (lTwo : X.card = 2) (rTwo : Y.card = 2)
    (lr : Disjoint X Y) (lt : Disjoint X (O t)) (rt : Disjoint Y (O t))
    (bc : b ∈ C) (gl : b ∉ X) (gr : b ∉ Y) (gt : b ∉ O t)
    (partition : X ∪ (O t ∪ Y) ∪ {b} = C) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  classical
  let L := swapIn A r {z,b}
  let R := swapIn O m Y
  let J := outerStock v O t \ C
  let K := homeStock v O t \ C
  have pout : ¬ Home v O t p := fun ht => (distinct s.paid).1 (s.psource.no_entry ht).symm
  have np : σ r ≠ p := fun eq => by
    have e : A r = X := pose.left eq
    have a : (A r).card = 2 := e ▸ lTwo
    simp [bare] at a
  have nm : σ r ≠ m := fun e => pose.frozen.out src.1 (e.symm ▸ hm)
  have zPaid (i : I) : v i z ≤ value v i (A i) := by
    have whole := pose.aside_whole src np nm i
    simpa only [bare,value,sum_singleton] using whole
  have inv := pose.outer_inventory s.paid pout hm lc
  have zin := (inv.image z).mpr ⟨r,src.1,by simp [bare]⟩
  have zj : z ∈ J := (mem_union.mp zin).resolve_right fun zX => zC (lc zX)
  have gc := bc
  have zg : z ≠ b := fun eq => zC (eq.symm ▸ gc)
  have leftInv : SideInventory (fun i => ¬ Home v O t i) L ((J ∪ X) ∪ {b}) := by
    have free : Disjoint ({z,b} : Finset G) ((J ∪ X) \ A r) := by
      rw [bare]
      refine disjoint_left.mpr ?_
      intro x pad old
      rcases mem_insert.mp pad with rfl|eq
      · exact (mem_sdiff.mp old).2 (mem_singleton_self _)
      rw [mem_singleton.mp eq] at old
      rcases mem_union.mp (mem_sdiff.mp old).1 with inJ|inX
      · exact (mem_sdiff.mp inJ).2 gc
      exact gl inX
    have move := inv.replace src.1 free
    have eq : (((J ∪ X) \ A r) ∪ {z,b}) = (J ∪ X) ∪ {b} := by
      rw [bare]
      ext x; simp only [mem_union,mem_sdiff,mem_insert,mem_singleton]
      constructor
      · rintro (⟨old,_⟩|rfl|eq)
        · exact Or.inl old
        · exact Or.inl (Or.inl zj)
        exact Or.inr eq
      rintro (old|eq)
      · by_cases xz : x = z
        · exact Or.inr (Or.inl xz)
        exact Or.inl ⟨old,xz⟩
      exact Or.inr (Or.inr eq)
    rwa [eq] at move
  have rightInv : SideInventory (Home v O t) R ((K ∪ O t) ∪ Y) := by
    have trim := s.lower_home_stock hm pout
    have fresh : Disjoint Y (homeStock v O t \ O m) := by
      rw [trim]
      refine disjoint_left.mpr ?_
      intro x xy hx
      rcases mem_union.mp hx with non|inT
      · exact (mem_sdiff.mp non).2 (rc xy)
      exact disjoint_left.mp rt xy inT
    have move := (homeStock_exact (t:=t) s.paid).replace hm fresh
    rwa [trim] at move
  have sep : Disjoint ((J ∪ X) ∪ {b}) ((K ∪ O t) ∪ Y) := by
    apply disjoint_left.mpr
    intro x a b
    simp only [mem_union,mem_singleton] at a b
    rcases a with (old|pair)|rfl <;> rcases b with (home|triple)|right
    · have h' := (mem_sdiff.mp home).1
      change x ∈ (univ.filter (Home v O t)).biUnion O at h'
      obtain ⟨i,inH,hi⟩ := mem_biUnion.mp h'
      obtain ⟨j,away,hj⟩ := (outerStock_exact x).mp (mem_sdiff.mp old).1
      exact away ((s.paid.unique i j x hi hj) ▸ (mem_filter.mp inH).2)
    · exact (mem_sdiff.mp old).2 ((s.paid.active t (by simp)).2 triple)
    · exact (mem_sdiff.mp old).2 (rc right)
    · exact (mem_sdiff.mp home).2 (lc pair)
    · exact disjoint_left.mp lt pair triple
    · exact disjoint_left.mp lr pair right
    · exact (mem_sdiff.mp home).2 gc
    · exact gt triple
    exact gr right
  have cover : (((J ∪ X) ∪ {b}) ∪ ((K ∪ O t) ∪ Y)) = univ := by
    ext x; simp only [mem_univ,iff_true,mem_union,mem_singleton]
    by_cases inC : x ∈ C
    · rw [← partition] at inC
      simp only [mem_union,mem_singleton] at inC
      tauto
    obtain ⟨i,hi⟩ := s.paid.outside x inC
    by_cases home : Home v O t i
    · apply Or.inr
      apply Or.inl
      apply Or.inl
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,home⟩,hi⟩,inC⟩
    exact Or.inl (Or.inl (Or.inl (mem_sdiff.mpr ⟨(outerStock_exact x).mpr ⟨i,home,hi⟩,inC⟩)))
  let F := splice v O L R t
  have tt : F t = O t := by
    change splice v O L R t t = O t
    rw [splice_home (.refl : Home v O t t)]
    exact swapIn_off _ (distinct s.paid).2.2
  have rm : F m = Y := by
    change splice v O L R t m = Y
    rw [splice_home hm]
    exact swapIn_self O m Y
  have rr : F r = {z,b} := by
    change splice v O L R t r = {z,b}
    rw [splice_outer src.1]
    exact swapIn_self A r {z,b}
  have offShape (i : I) (it : i ≠ t) :
      (∃ q, F i = {q}) ∨ ((F i).card = 2 ∧ F i ⊆ insert z C) := by
    by_cases im : i = m
    · subst i
      exact Or.inr ⟨by rwa [rm],by rw [rm]; exact rc.trans (subset_insert _ _)⟩
    by_cases ir : i = r
    · subst i
      exact Or.inr ⟨by rw [rr]; exact card_pair zg,by rw [rr]; simp [insert_subset,gc]⟩
    by_cases home : Home v O t i
    · have ip : i ≠ p := fun eq => pout (eq ▸ home)
      obtain ⟨q,_,eq⟩ := s.paid.bare i (by simp [it,im,ip])
      exact Or.inl ⟨q,by
        change splice v O L R t i = {q}
        rw [splice_home home]
        exact (swapIn_off _ im).trans eq⟩
    have fe : F i = A i := by
      change splice v O L R t i = A i
      rw [splice_outer home]; exact swapIn_off _ ir
    by_cases left : σ i = p
    · have eq := fe.trans (pose.left left)
      exact Or.inr ⟨by rwa [eq],by rw [eq]; exact lc.trans (subset_insert _ _)⟩
    have nm' : σ i ≠ m := fun eq => pose.frozen.out home (eq.symm ▸ hm)
    obtain ⟨q,_,eq⟩ := pose.aside_mem s.paid home left nm'
    exact Or.inl ⟨q,fe.trans eq⟩
  apply splice_lit (D:=O t) (z:=z) (h:=h) (C:=C) leftInv rightInv sep cover ?_ ?_ s.trial.nn s.highest.best ?_
  · intro i
    by_cases it : i = t
    · subst i
      exact Or.inr tt
    rcases offShape i it with ⟨q,eq⟩|⟨two,_⟩
    · exact Or.inl (by change (F i).card ≤ 2; simp [eq])
    exact Or.inl two.le
  · intro i two
    by_cases it : i = t
    · subst i
      change (F t).card = 2 at two
      rw [tt,s.triple] at two
      omega
    rcases offShape i it with ⟨q,eq⟩|⟨_,sub⟩
    · change (F i).card = 2 at two
      simp [eq] at two
    exact sub
  intro i
  change v i h ≤ value v i (F i) ∧ v i z ≤ value v i (F i) ∧ Heads v i (O t) (value v i (F i))
  by_cases im : i = m
  · subst i
    rw [rm]
    have hy := floor
    exact ⟨hy,small,heads_of_ge s.trial.nn (tLow.trans hy)⟩
  have advance : value v i (A i) ≤ value v i (F i) := by
    by_cases ir : i = r
    · subst i
      rw [rr,bare]
      exact mono_value s.trial.nn _ (by simp)
    by_cases home : Home v O t i
    · change value v i (A i) ≤ value v i (splice v O L R t i)
      rw [splice_home home,pose.home i home]
      exact le_of_eq (congrArg (value v i) (swapIn_off _ im).symm)
    change value v i (A i) ≤ value v i (splice v O L R t i)
    rw [splice_outer home]
    exact le_of_eq (congrArg (value v i) (swapIn_off _ ir).symm)
  have old := (pose.rise i).trans advance
  exact ⟨(s.paid.paid i h s.highest.label).trans old,(zPaid i).trans advance,
    fun y hy => (s.paid.efx i t y hy).trans old⟩

theorem mixed_keep_bare (pose : Pose v O p t m {c,u} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (hm : Home v O t m)
    (src : OuterSource v O t A r) (bare : A r = {z}) (zC : z ∉ C)
    (tLow : value v m (O t) ≤ v m h) (small : v m z ≤ value v m {h,e}) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  obtain ⟨lc,rc,lTwo,rTwo,lr,lt,rt,gl,gr,gt,partition⟩ := s.mixed_split_stock pe ne
  have floor : v m h ≤ value v m ({h,e} : Finset G) := atom_le s.trial.nn _ (by simp)
  exact s.keep_with_inventory pose hm src bare zC tLow floor small lc rc lTwo rTwo
    lr lt rt s.spare.mem gl gr gt partition

end TwoLow
#print axioms TwoLow.mixed_keep_bare
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A W : I → Finset G} {C : Finset G}
  {p t m r : I} {rank : I → ℕ} {h u g c e z a b : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem paid_sale_stock (pe : O p = {c,e}) (ne : c ≠ e)
    (sale : (a = e ∧ b = g) ∨ (a = g ∧ b = e)) :
    let X := ({c,u} : Finset G)
    let Q := ({h,a} : Finset G)
    X ⊆ C ∧ Q ⊆ C ∧ b ∈ C ∧ X.card = 2 ∧ Q.card = 2 ∧
      Disjoint X Q ∧ Disjoint X (O t) ∧ Disjoint Q (O t) ∧
      b ∉ X ∧ b ∉ Q ∧ b ∉ O t ∧ X ∪ (O t ∪ Q) ∪ {b} = C := by
  obtain ⟨lc,rc,lTwo,rTwo,lr,lt,rt,gl,gr,gt,partition⟩ := s.mixed_split_stock pe ne
  have ep : e ∈ O p := by rw [pe]; simp
  have ec := (s.paid.active p (by simp)).2 ep
  have hc := s.highest.label
  have gc := s.spare.mem
  rcases sale with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨lc,rc,gc,lTwo,rTwo,lr,lt,rt,gl,gr,gt,partition⟩
  have he : h ≠ b := by
    intro eq
    exact (distinct s.paid).2.1 (s.paid.unique _ _ b ep (eq ▸ s.at_m))
  have eg : b ≠ a := fun eq => s.spare.free p (eq ▸ ep)
  have et : b ∉ O t := fun bad => (distinct s.paid).1 (s.paid.unique _ _ b ep bad)
  have ex : b ∉ ({c,u} : Finset G) := fun bad =>
    disjoint_left.mp lr bad (by simp)
  have hx : h ∉ ({c,u} : Finset G) := fun bad =>
    disjoint_left.mp lr bad (by simp)
  have ht : h ∉ O t := fun bad => disjoint_left.mp rt (by simp) bad
  refine ⟨lc,by simp [insert_subset,hc,gc],ec,lTwo,card_pair s.hg,?_,lt,?_,ex,
    by simp [he.symm,eg],et,?_⟩
  · refine disjoint_left.mpr ?_
    intro x xx xx'
    simp only [mem_insert,mem_singleton] at xx'
    rcases xx' with rfl|rfl
    · exact hx xx
    exact gl xx
  · refine disjoint_left.mpr ?_
    intro x xx' xt
    simp only [mem_insert,mem_singleton] at xx'
    rcases xx' with rfl|rfl
    · exact ht xt
    exact gt xt
  rw [← partition]
  ext x; simp only [mem_union,mem_insert,mem_singleton]
  tauto

/-- If the actual bare source costs at least h at m, let its old
outside path purchase the chosen h-pair. Its released physical label
moves to m, padded with the other atom. -/
theorem shift_with_inventory {X Q : Finset G} {b : G}
    (pose : Pose v O p t m X (O m) A σ)
    (hm : Home v O t m) (src : OuterSource v O t A r) (bare : A r = {z}) (zC : z ∉ C)
    (tLow : value v m (O t) ≤ v m h) (large : v m h ≤ v m z)
    (step : Slide v O t A W r Q)
    (xc : X ⊆ C) (qc : Q ⊆ C) (bc : b ∈ C) (x2 : X.card = 2) (q2 : Q.card = 2)
    (xq : Disjoint X Q) (xt : Disjoint X (O t)) (qt : Disjoint Q (O t))
    (bx : b ∉ X) (bq : b ∉ Q) (bt : b ∉ O t)
    (part : X ∪ (O t ∪ Q) ∪ {b} = C) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  classical
  have pout : ¬ Home v O t p := fun ht => (distinct s.paid).1 (s.psource.no_entry ht).symm
  obtain ⟨i,j,io,jo,ij,pairJ,pairI,_,zold,lInv,bareW⟩ :=
    pose.mount_bare s.paid pout hm xc qc xq zC bare step
  let J := outerStock v O t \ C
  let K := homeStock v O t \ C
  let R := swapIn O m {z,b}
  have zK : z ∉ K := by
    intro zin
    have h' := (mem_sdiff.mp zin).1
    change z ∈ (univ.filter (Home v O t)).biUnion O at h'
    obtain ⟨l,home,hz⟩ := mem_biUnion.mp h'
    obtain ⟨k,out,kz⟩ := (outerStock_exact z).mp zold
    exact out ((s.paid.unique l k z hz kz) ▸ (mem_filter.mp home).2)
  have rInv : SideInventory (Home v O t) R ((K ∪ O t) ∪ {z,b}) := by
    have trim := s.lower_home_stock hm pout
    have dis : Disjoint ({z,b} : Finset G) (homeStock v O t \ O m) := by
      rw [trim]
      refine disjoint_left.mpr ?_
      intro x pack old
      simp only [mem_insert,mem_singleton] at pack
      rcases pack with rfl|rfl
      · exact (mem_union.mp old).elim zK (fun t' => zC ((s.paid.active t (by simp)).2 t'))
      exact (mem_union.mp old).elim (fun b' => (mem_sdiff.mp b').2 bc) bt
    have move := (homeStock_exact (t:=t) s.paid).replace hm dis
    rwa [trim] at move
  have sep : Disjoint (J.erase z ∪ X ∪ Q) (K ∪ O t ∪ {z,b}) := by
    refine disjoint_left.mpr ?_
    intro x l rmem
    simp only [mem_union,mem_insert,mem_singleton] at l rmem
    rcases l with (jl|xl)|ql <;> rcases rmem with (kr|tr)|rfl|rfl
    · have hout := (mem_sdiff.mp (mem_of_mem_erase jl)).1
      have hin := (mem_sdiff.mp kr).1
      change x ∈ (univ.filter (Home v O t)).biUnion O at hin
      obtain ⟨l,home,hx⟩ := mem_biUnion.mp hin
      obtain ⟨k,out,kx⟩ := (outerStock_exact x).mp hout
      exact out ((s.paid.unique l k x hx kx) ▸ (mem_filter.mp home).2)
    · exact (mem_sdiff.mp (mem_of_mem_erase jl)).2 ((s.paid.active t (by simp)).2 tr)
    · exact (mem_erase.mp jl).1 rfl
    · exact (mem_sdiff.mp (mem_of_mem_erase jl)).2 bc
    · exact (mem_sdiff.mp kr).2 (xc xl)
    · exact disjoint_left.mp xt xl tr
    · exact zC (xc xl)
    · exact bx xl
    · exact (mem_sdiff.mp kr).2 (qc ql)
    · exact disjoint_left.mp qt ql tr
    · exact zC (qc ql)
    exact bq ql
  have full : (J.erase z ∪ X ∪ Q) ∪ (K ∪ O t ∪ {z,b}) = univ := by
    ext x; simp only [mem_univ,iff_true,mem_union,mem_insert,mem_singleton]
    by_cases inC : x ∈ C
    · rw [← part] at inC
      simp only [mem_union,mem_singleton] at inC
      tauto
    by_cases xz : x = z
    · exact Or.inr (Or.inr (Or.inl xz))
    obtain ⟨l,hx⟩ := s.paid.outside x inC
    by_cases home : Home v O t l
    · apply Or.inr
      apply Or.inl
      apply Or.inl
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,home⟩,hx⟩,inC⟩
    exact Or.inl (Or.inl (Or.inl
      (mem_erase.mpr ⟨xz,mem_sdiff.mpr ⟨(outerStock_exact x).mpr ⟨l,home,hx⟩,inC⟩⟩)))
  let F := splice v O W R t
  have tt : F t = O t := by
    change splice v O W R t t = O t
    rw [splice_home (.refl : Home v O t t)]
    exact swapIn_off _ (distinct s.paid).2.2
  have rm : F m = {z,b} := by
    change splice v O W R t m = {z,b}
    rw [splice_home hm]
    exact swapIn_self _ _ _
  have offShape (l : I) (lt' : l ≠ t) :
      (∃ q, F l = {q}) ∨ ((F l).card = 2 ∧ F l ⊆ insert z C) := by
    by_cases lm : l = m
    · subst l
      have zb : z ≠ b := fun e => zC (e.symm ▸ bc)
      exact Or.inr ⟨by rw [rm]; exact card_pair zb,by rw [rm]; simp [insert_subset,bc]⟩
    by_cases home : Home v O t l
    · have lp : l ≠ p := fun eq => pout (eq ▸ home)
      obtain ⟨q,_,eq⟩ := s.paid.bare l (by simp [lt',lm,lp])
      exact Or.inl ⟨q,by
        change splice v O W R t l = {q}
        rw [splice_home home]
        exact (swapIn_off _ lm).trans eq⟩
    have fW : F l = W l := splice_outer home
    by_cases li : l = i
    · subst l
      rw [fW,pairI]
      exact Or.inr ⟨q2,qc.trans (subset_insert _ _)⟩
    by_cases lj : l = j
    · subst l
      rw [fW,pairJ]
      exact Or.inr ⟨x2,xc.trans (subset_insert _ _)⟩
    obtain ⟨q,_,_,eq⟩ := bareW l home li lj
    exact Or.inl ⟨q,fW.trans eq⟩
  have np : σ r ≠ p := fun eq => by
    have a : (A r).card = 2 := (pose.left eq) ▸ x2
    simp [bare] at a
  have nm : σ r ≠ m := fun e => pose.frozen.out src.1 (e.symm ▸ hm)
  have zPaid (l : I) : v l z ≤ value v l (A l) := by
    simpa only [bare,value,sum_singleton] using pose.aside_whole src np nm l
  apply splice_lit (D:=O t) (z:=z) (h:=h) (C:=C) lInv rInv sep full ?_ ?_ s.trial.nn s.highest.best ?_
  · intro l
    by_cases it : l = t
    · subst l
      exact Or.inr tt
    rcases offShape l it with ⟨q,eq⟩|⟨two,_⟩
    · exact Or.inl (by change (F l).card ≤ 2; simp [eq])
    exact Or.inl two.le
  · intro l two
    by_cases it : l = t
    · subst l
      change (F t).card = 2 at two
      rw [tt,s.triple] at two
      omega
    rcases offShape l it with ⟨q,eq⟩|⟨_,sub⟩
    · change (F l).card = 2 at two
      simp [eq] at two
    exact sub
  intro l
  change v l h ≤ value v l (F l) ∧ v l z ≤ value v l (F l) ∧ Heads v l (O t) (value v l (F l))
  by_cases lm : l = m
  · subst l
    rw [rm]
    have vz : v m z ≤ value v m ({z,b} : Finset G) := atom_le s.trial.nn _ (by simp)
    exact ⟨large.trans vz,vz,heads_of_ge s.trial.nn (tLow.trans (large.trans vz))⟩
  have advance : value v l (A l) ≤ value v l (F l) := by
    by_cases home : Home v O t l
    · change value v l (A l) ≤ value v l (splice v O W R t l)
      rw [splice_home home,pose.home l home]
      exact le_of_eq (congrArg (value v l) (swapIn_off _ lm).symm)
    change value v l (A l) ≤ value v l (splice v O W R t l)
    rw [splice_outer home]
    exact step.better.rise l
  have old := (pose.rise l).trans advance
  exact ⟨(s.paid.paid l h s.highest.label).trans old,(zPaid l).trans advance,
    fun y hy => (s.paid.efx l t y hy).trans old⟩

theorem mixed_shift_bare (pose : Pose v O p t m {c,u} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (hm : Home v O t m)
    (src : OuterSource v O t A r) (bare : A r = {z}) (zC : z ∉ C)
    (tLow : value v m (O t) ≤ v m h) (large : v m h ≤ v m z)
    (sale : (a = e ∧ b = g) ∨ (a = g ∧ b = e))
    (step : Slide v O t A W r {h,a}) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  obtain ⟨xc,qc,bc,x2,q2,xq,xt,qt,bx,bq,bt,part⟩ := s.paid_sale_stock pe ne sale
  exact s.shift_with_inventory pose hm src bare zC tLow large step
    xc qc bc x2 q2 xq xt qt bx bq bt part

end TwoLow
#print axioms TwoLow.paid_sale_stock
#print axioms TwoLow.mixed_shift_bare
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G}
  {p t m r j : I} {rank : I → ℕ} {h u g c e z a : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

/-- Neither high-pad offer can be supplied by an exterior bare source
in the mixed winner. The centre either buys z from h+e without a sale,
or can take z itself after the offered high pair actually sells. -/
theorem no_bare_high_sale (pose : Pose v O p t m {c,u} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (hm : Home v O t m)
    (src : OuterSource v O t A r) (bare : A r = {z}) (zC : z ∉ C)
    (tLow : value v m (O t) ≤ v m h) (la : a = e ∨ a = g)
    (path : Walk (Away v O t A) r j) (out : ¬ Home v O t j)
    (bid : value v j (A j) < value v j {h,a}) : False := by
  apply s.trial.no
  by_cases small : v m z ≤ value v m {h,e}
  · exact s.mixed_keep_bare pose pe ne hm src bare zC tLow small
  have hPay : v m h ≤ value v m {h,e} := atom_le s.trial.nn _ (by simp)
  have large : v m h ≤ v m z := hPay.trans (le_of_not_ge small)
  obtain ⟨W,step⟩ := give pose.clear path out bid
  rcases la with rfl|rfl
  · exact s.mixed_shift_bare pose pe ne hm src bare zC tLow large (Or.inl ⟨rfl,rfl⟩) step
  exact s.mixed_shift_bare pose pe ne hm src bare zC tLow large (Or.inr ⟨rfl,rfl⟩) step

theorem no_bare_opposite_mixed (pose : Pose v O p t m {c,u} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (hm : Home v O t m)
    (src : OuterSource v O t A r) (bare : A r = {z}) (zC : z ∉ C)
    (tLow : value v m (O t) ≤ v m h)
    (path : Walk (Away v O t A) r j) (out : ¬ Home v O t j)
    (bid : value v j (A j) < value v j {e,u}) : False := by
  have eu : e ≠ h := fun eq => (distinct s.paid).2.1
    (s.paid.unique _ _ e (by rw [pe]; simp) (eq.symm ▸ s.at_m))
  have core : u ∈ C := (s.paid.active m (by simp)).2 (by rw [s.topPair];simp)
  have mono : value v j {e,u} ≤ value v j {h,e} := by
    have a : ({e,u} : Finset G) = {u,e} := by ext x; simp [or_comm]
    rw [a]
    exact major_pair s.trial.nn eu.symm (s.highest.best j u core)
  exact s.no_bare_high_sale pose pe ne hm src bare zC tLow (Or.inl rfl) path out (bid.trans_le mono)

/-- The other mixed pair is paid on the left of a selected mixed
winner. Active supply would contradict the selected maximum; bare
supply has the explicit price returns above. -/
theorem mixed_winner_other_paid (pose : Pose v O p t m {c,u} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (hm : Home v O t m)
    (tLow : value v m (O t) ≤ v m h)
    (legal : Finset G → (I → Finset G) → Prop)
    (best : ∀ Q W τ, Pose v O p t m Q (O m) W τ → legal Q W →
      ¬ (Rise v A W ∧ ∃ j, value v j (A j) < value v j (W j)))
    (admit : ∀ W, legal {e,u} W) :
    ∀ j, ¬ Home v O t j → value v j {e,u} ≤ value v j (A j) := by
  intro j out
  apply le_of_not_gt
  intro claim
  obtain ⟨r,src,path⟩ := pose.clear.source out
  obtain ⟨W,act⟩ := give pose.clear path out claim
  have lp : σ r ≠ p := fun eq => pose.at_inner_max legal best eq act (admit W)
  have lm : σ r ≠ m := fun eq => pose.frozen.out src.1 (eq.symm ▸ hm)
  obtain ⟨z,zc,bare⟩ := pose.aside_mem s.paid src.1 lp lm
  exact s.no_bare_opposite_mixed pose pe ne hm src bare zc tLow path out claim

/-- With either admissibility or a separate proof that the active
ticket is not a source, every left row pays h+g. The disjunction
distinguishes the two price cases of [1459]. -/
theorem mixed_winner_high_paid (pose : Pose v O p t m {c,u} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (hm : Home v O t m)
    (tLow : value v m (O t) ≤ v m h)
    (noActive : ∀ r, OuterSource v O t A r → σ r ≠ p) :
    ∀ j, ¬ Home v O t j → value v j {h,g} ≤ value v j (A j) := by
  intro j out
  apply le_of_not_gt
  intro claim
  obtain ⟨r,src,path⟩ := pose.clear.source out
  have lm : σ r ≠ m := fun eq => pose.frozen.out src.1 (eq.symm ▸ hm)
  obtain ⟨z,zc,bare⟩ := pose.aside_mem s.paid src.1 (noActive r src) lm
  exact s.no_bare_high_sale pose pe ne hm src bare zc tLow (Or.inr rfl) path out claim

end TwoLow
#print axioms TwoLow.no_bare_high_sale
#print axioms TwoLow.no_bare_opposite_mixed
#print axioms TwoLow.mixed_winner_other_paid
#print axioms TwoLow.mixed_winner_high_paid
end EFXNPlusFive.CommonTopMenu
