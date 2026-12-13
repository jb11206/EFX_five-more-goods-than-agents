import EFXNPlusFive.CommonTopSelector
import EFXNPlusFive.Quartet

/-!
# Overlap-free alternate-triple return [1844]

R is exactly the old t cone; X is its complement minus p. The new X
seats are actual packets. In particular the old T is only a price at t.
The old and current X graphs are distinguished throughout.
-/

namespace EFXNPlusFive.CommonTopRepair
open Finset
open EFXNPlusFive.Quartet
noncomputable section

variable {I G : Type*} [DecidableEq G]
variable {v : I → G → ℝ} {W : I → ℝ} {D : Finset G} {p m t k : I}
variable {B O : I → Finset G} {σ : Equiv.Perm I}
variable {h u s a b j c e : G}

def Arrow (v : I → G → ℝ) (O : I → Finset G) (i r : I) : Prop :=
  value v i (O i) < value v i (O r)

def InX (v : I → G → ℝ) (O : I → Finset G) (p t i : I) : Prop :=
  i ≠ p ∧ ¬ Walk (Arrow v O) t i

def XArrow (v : I → G → ℝ) (O B : I → Finset G) (p t i r : I) : Prop :=
  InX v O p t i ∧ InX v O p t r ∧ Arrow v B i r

/-- Only prices on old R and on the new X are identified. The former
T receipt is never required to coexist with D. -/
structure Cone (v : I → G → ℝ) (O B : I → Finset G) (W : I → ℝ)
    (p m t : I) (h u : G) : Prop where
  noCycle : Clear (Arrow v O)
  outside : ¬ Walk (Arrow v O) t p
  inside : Walk (Arrow v O) t m
  original : O m = {h,u}
  oldPrice : ∀ i, Walk (Arrow v O) t i → W i = value v i (O i)
  retained : ∀ i, Walk (Arrow v O) t i → i ≠ t → i ≠ m → B i = O i
  newPrice : ∀ i, InX v O p t i → W i = value v i (B i)
  origin : ∀ r, InX v O p t r → ∀ q, B r = {q} → ∃ i, InX v O p t i ∧ O i = {q}
  clearX : Clear (XArrow v O B p t)

theorem Cone.away (C : Cone v O B W p m t h u) {i : I} (x : InX v O p t i) :
    Other p m i ∧ i ≠ t :=
  ⟨⟨x.1,fun he => x.2 (he.symm ▸ C.inside)⟩,fun he => x.2 (by rw [he])⟩

theorem Cone.bare_price (C : Cone v O B W p m t h u) {r : I} {q : G}
    (xr : InX v O p t r) (bare : B r = {q}) (src : ∀ i, ¬ XArrow v O B p t i r)
    (i) (hi : Other p m i) : v i q ≤ W i := by
  by_cases ri : Walk (Arrow v O) t i
  · obtain ⟨z,xz,eq⟩ := C.origin r xr q bare
    rw [C.oldPrice i ri]
    have bound : value v i (O z) ≤ value v i (O i) :=
      le_of_not_gt (fun h' => xz.2 (ri.tail h'))
    simpa only [eq,value,sum_singleton] using bound
  have xi : InX v O p t i := ⟨hi.1,ri⟩
  rw [C.newPrice i xi]
  have bound : value v i (B r) ≤ value v i (B i) :=
    le_of_not_gt (fun h' => src i ⟨xi,xr,h'⟩)
  simpa only [bare,value,sum_singleton] using bound

/-- Construct an intact-M return permutation from old reachability alone. -/
theorem Cone.return_path (C : Cone v O B W p m t h u)
    (S : Stage D {h,u,s,a,b,j} p m t B)
    (path : Route (Arrow v O) t k σ) : RPath v W B p m t k h u s a j σ := by
  have fix (i) (outside : ¬ Walk (Arrow v O) t i) : σ i = i :=
    by_contra (fun ne => outside (path.along i ne).1)
  refine ⟨fix p C.outside,path.endslot,?_⟩
  intro i ip ik
  have nt : σ i ≠ t := fun e => ik (σ.injective (e.trans path.endslot.symm))
  have np : σ i ≠ p := fun e => ip (σ.injective (e.trans (fix p C.outside).symm))
  by_cases ri : Walk (Arrow v O) t i
  · have dest : Walk (Arrow v O) t (σ i) := by
      rcases path.loose i ik with eq|edge
      · rwa [eq]
      · exact ri.tail edge
    have old : placed B p m t h u s a j (σ i) = O (σ i) := by
      by_cases hm : σ i = m
      · rw [hm,S.placed_m,C.original]
      rw [placed_other ⟨np,hm⟩ nt, C.retained _ dest nt hm]
    rw [old,C.oldPrice i ri]
    rcases path.loose i ik with eq|edge
    · rw [eq]
    · exact le_of_lt edge
  · have xi : InX v O p t i := ⟨ip,ri⟩
    rw [fix i ri, placed_other (C.away xi).1 (C.away xi).2, C.newPrice i xi]

theorem Cone.old_path [Fintype I] (C : Cone v O B W p m t h u)
    (S : Stage D {h,u,s,a,b,j} p m t B) (rk : Walk (Arrow v O) t k) :
    ∃ τ, RPath v W B p m t k h u s a j τ := by
  obtain ⟨τ,path⟩ := route C.noCycle rk
  exact ⟨τ,C.return_path S path⟩

/-- The mixed claimant points back to m. Therefore the chosen t path
avoids m, including when the claimant is t itself. -/
theorem Cone.mixed_path [Fintype I] (C : Cone v O B W p m t h u)
    (S : Stage D {h,u,s,a,b,j} p m t B) (rk : Walk (Arrow v O) t k)
    (wantM : W k < value v k {h,u}) :
    ∃ τ, Travel v W B p m t k τ ∧ ∀ i, InX v O p t i → τ i = i := by
  obtain ⟨τ,path⟩ := route C.noCycle rk
  have edge : Arrow v O k m := by
    unfold Arrow
    rw [C.original, ← C.oldPrice k rk]
    exact wantM
  have fm : τ m = m := by
    by_contra ne
    exact no_loop C.noCycle (path.along _ ne).2 edge
  have rpath := C.return_path S path
  refine ⟨τ,⟨rpath.pfix,fm,path.endslot,?_⟩,?_⟩
  · intro i hi ne
    have off : Other p m (τ i) := ⟨fun e => hi.1 (τ.injective (e.trans rpath.pfix.symm)),
        fun e => hi.2 (τ.injective (e.trans fm.symm))⟩
    have nt : τ i ≠ t := fun e => ne (τ.injective (e.trans path.endslot.symm))
    have pay := rpath.along i hi.1 ne
    rwa [placed_other off nt] at pay
  · intro i xi
    by_contra ne
    exact xi.2 (path.along _ ne).1

omit [DecidableEq G] in
/-- The old t permutation is disjoint from X. Both endpoint choices give
the same physical X packets, even though the R receipts differ. -/
theorem unchanged {Y : Finset G} (xi : InX v O p t k)
    (fixed : ∀ i, InX v O p t i → σ i = i) :
    switched B σ t Y k = B k := by
  classical
  have ne : k ≠ t := fun he => xi.2 (by rw [he])
  simp [switched,fixed k xi,ne]

/-- A genuine X source and simple improving path to the requesting row.
No existence of a special supplier is postulated. -/
theorem Cone.source [Fintype I] (C : Cone v O B W p m t h u)
    (xk : InX v O p t k) :
    ∃ r τ, InX v O p t r ∧ (∀ i, ¬ XArrow v O B p t i r) ∧
      Route (XArrow v O B p t) r k τ := by
  obtain ⟨r,src,path⟩ := source_path C.clearX k
  obtain ⟨τ,way⟩ := route C.clearX path
  refine ⟨r,τ,?_,src,way⟩
  rcases Relation.ReflTransGen.cases_head path with e | ⟨_,edge,_⟩
  · rw [e]; exact xk
  · exact edge.1

variable {r z : I} {τ : Equiv.Perm I}

omit [DecidableEq G] in
theorem outside_fixed (path : Route (XArrow v O B p t) r z τ)
    (xz : InX v O p t z) {i : I} (no : ¬ InX v O p t i) : τ i = i := by
  have iz : i ≠ z := fun e => no (e.symm ▸ xz)
  exact (path.loose i iz).resolve_right (fun e => no e.1)

omit [DecidableEq G] in
theorem stays_inside (path : Route (XArrow v O B p t) r z τ)
    (xz : InX v O p t z) (i : I) : InX v O p t (τ i) ↔ InX v O p t i := by
  constructor
  · intro hi
    by_contra n
    exact n ((outside_fixed path xz n) ▸ hi)
  · intro hi
    by_contra n
    have f := outside_fixed path xz n
    exact n ((τ.injective f).symm ▸ hi)

/-- Transport a current X route to the real receipt map in either R
construction. Every non-X row stays fixed, including both centres. -/
theorem delivery_of_path {Q : I → Finset G} {Y : Finset G}
    (C : Cone v O B W p m t h u)
    (path : Route (XArrow v O B p t) r z τ)
    (xz : InX v O p t z) (eq : ∀ i, InX v O p t i → Q i = B i)
    (strict : value v z (B z) < value v z Y) :
    Delivery v Q p m r z τ Y := by
  refine ⟨outside_fixed path xz (fun h' => h'.1 rfl),
    outside_fixed path xz (fun h' => h'.2 C.inside),path.endslot,?_,?_⟩
  · intro i _ iz
    rcases path.loose i iz with f|e
    · rw [f]
    · rw [eq _ e.1, eq _ e.2.1]
      exact le_of_lt e.2.2
  · rw [eq z xz]; exact strict.le

/-- The conclusion needed by the comparison sweeps: an actual X-only
placement of a+j. All other X receipts are the original X singleton
packets in some order. D survives as a head budget, not as a ticket. -/
structure Exit (v : I → G → ℝ) (O B : I → Finset G) (W : I → ℝ) (D : Finset G)
    (p t : I) (h a j : G) (Q : I → Finset G) (r z : I) : Prop where
  source : InX v O p t r
  former : B r = D
  buyer : InX v O p t z
  award : Q z = {a,j}
  strict : W z < value v z (Q z)
  gain : ∀ i, InX v O p t i → W i ≤ value v i (Q i)
  heads : ∀ i, InX v O p t i → Pays v (fun y => v y h) D i (value v i (Q i))
  other : ∀ i, InX v O p t i → i ≠ z → ∃ q, Q i = {q}
  exact_bare : ∃ τ : Equiv.Perm I, τ z = r ∧ (∀ i, ¬ InX v O p t i → τ i = i) ∧
    ∀ i, InX v O p t i → i ≠ z → Q i = B (τ i)
  unique : ∀ i l, InX v O p t i → InX v O p t l → ∀ x ∈ Q i, x ∈ Q l → i = l
  released : ∀ i, InX v O p t i → ∀ x ∈ D, x ∉ Q i

theorem Cone.exit (C : Cone v O B W p m t h u)
    (S : Stage D {h,u,s,a,b,j} p m t B) (three : D.card = 3)
    (old : ∀ i, Pays v (fun y => v y h) D i (W i))
    (path : Route (XArrow v O B p t) r z τ)
    (xr : InX v O p t r) (former : B r = D)
    (xz : InX v O p t z) (strict : W z < value v z {a,j}) :
    ∃ Q, Exit v O B W D p t h a j Q r z := by
  classical
  let Q := switched B τ r {a,j}
  have resp : Q z = {a,j} := by simp [Q,switched,path.endslot]
  have ne (i) (iz : i ≠ z) : τ i ≠ r :=
    fun e => iz (τ.injective (e.trans path.endslot.symm))
  have kept (i) (iz : i ≠ z) : Q i = B (τ i) := by
    simp [Q,switched,ne i iz]
  have preserve (i) (xi : InX v O p t i) : W i ≤ value v i (Q i) := by
    by_cases iz : i = z
    · rw [iz,resp]; exact strict.le
    rw [kept _ iz, C.newPrice i xi]
    rcases path.loose i iz with e|e
    · rw [e]
    · exact le_of_lt e.2.2
  have off (i) (xi : InX v O p t i) :=
    C.away ((stays_inside path xz i).mpr xi)
  have old_unique (i l : I) (xi : InX v O p t i) (xl : InX v O p t l)
      (x : G) (hi : x ∈ B i) (hl : x ∈ B l) : i = l :=
    S.uniq i l (C.away xi).1 (C.away xl).1 (C.away xi).2 (C.away xl).2 x hi hl
  have award_free (x) (hx : x ∈ Q z) : x ∈ ({h,u,s,a,b,j} : Finset G) := by
    rw [resp] at hx
    rcases mem_insert.mp hx with e|e
    · rw [e]; simp
    · rw [mem_singleton.mp e]; simp
  have only (i) (xi : InX v O p t i) (iz : i ≠ z) (x) (hx : x ∈ Q i) : x ∉ Q z := by
    rw [kept i iz] at hx
    exact fun hz => S.free _ (off i xi).1 (off i xi).2 x hx (award_free x hz)
  refine ⟨Q,xr,former,xz,resp,by rwa [resp],preserve,
    fun i xi => (old i).mono (preserve i xi),?_,
    ⟨τ,path.endslot,fun _ => outside_fixed path xz,fun i _ => kept i⟩,?_,?_⟩
  · intro i xi iz
    rw [kept i iz]
    rcases S.shape _ (off i xi).1 (off i xi).2 with bad|ok
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by rw [three]; decide)
      have xt := (stays_inside path xz i).mpr xi
      exact (ne i iz (old_unique _ _ xt xr x (bad.symm ▸ hx) (former.symm ▸ hx))).elim
    exact ok
  · intro i l xi xl x hi hl
    by_cases iz : i = z
    · by_cases lz : l = z
      · exact iz.trans lz.symm
      exact (only l xl lz x hl (iz ▸ hi)).elim
    by_cases lz : l = z
    · exact (only i xi iz x hi (lz ▸ hl)).elim
    rw [kept _ iz] at hi
    rw [kept _ lz] at hl
    exact τ.injective (old_unique _ _ ((stays_inside path xz i).mpr xi)
      ((stays_inside path xz l).mpr xl) x hi hl)
  · intro i xi x hx hi
    have orig : x ∈ B r := former.symm ▸ hx
    by_cases iz : i = z
    · exact S.free _ (C.away xr).1 (C.away xr).2 x orig (award_free x (iz ▸ hi))
    rw [kept _ iz] at hi
    exact ne i iz (old_unique _ _ ((stays_inside path xz i).mpr xi) xr x hi orig)

#print axioms Cone.exit

theorem Six.reverse (X : Six h u s a b j) : Six h u s b a j := by
  obtain ⟨hh,hu,hs,ha,hb⟩ := X
  simp only [mem_insert,mem_singleton,not_or] at hh hu hs ha
  constructor
  · simp only [mem_insert,mem_singleton,not_or]
    exact ⟨hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.1,hh.2.2.2.2⟩
  · simp only [mem_insert,mem_singleton,not_or]
    exact ⟨hu.1,hu.2.2.1,hu.2.1,hu.2.2.2⟩
  · simp only [mem_insert,mem_singleton,not_or]
    exact ⟨hs.2.1,hs.1,hs.2.2⟩
  · simp only [mem_insert,mem_singleton,not_or]
    exact ⟨Ne.symm ha.1,hb⟩
  · exact ha.2

/-- Price data preceding [1844]. All D payments are at current X prices
or original R prices. Only the genuine private sponsor s occurs. -/
structure Bank (v : I → G → ℝ) (W : I → ℝ) (D : Finset G) (p m : I)
    (h u s a b j : G) : Prop where
  three : D.card = 3
  top : ∀ i g, g ∈ core8 D h u a b j → v i g ≤ v i h
  paid : ∀ i, Pays v (fun y => v y h) D i (W i)
  oldP : W p = value v p {a,b}
  P : ∀ i, Other p m i → value v i {a,b} ≤ W i
  lowArm : ∀ i, Other p m i → value v i {b,j} ≤ W i
  gain : W p < v p s
  privatePrice : ∀ i, Other p m i → v i s ≤ W i
  cheapAtP : Heads v p D (v p h)
  cover : v m h ≤ v m s
  lowSide : ∃ U : Finset G, value v m U ≤ v m h ∧
    ∀ x ∈ D, x ∉ U → v m h + v m x ≤ v m s

theorem Bank.atM (nn : ∀ i g, 0 ≤ v i g) (A : Bank v W D p m h u s a b j) :
    Pays v (fun i => v i h) D m (v m s) := by
  obtain ⟨U,low,free⟩ := A.lowSide
  exact ⟨A.cover, low_side_heads nn m h s U A.three low
    (fun x hx => A.top m x (by simp [core8,hx])) A.cover free⟩

theorem Bank.mixed (A : Bank v W D p m h u s a b j)
    (X : Six h u s c e j) (arms : (c = a ∧ e = b) ∨ (c = b ∧ e = a))
    (want : W k < value v k {c,u}) : W k < value v k {h,u} := by
  have hu : h ≠ u := fun eq => X.hfree (by rw [eq]; simp)
  have cu : c ≠ u := fun eq => X.ufree (by rw [← eq]; simp)
  have ca := A.top k c (by rcases arms with ⟨e',_⟩|⟨e',_⟩ <;> rw [e'] <;> simp [core8])
  apply want.trans_le
  simp only [value, sum_insert (show c ∉ ({u} : Finset G) by simpa using cu),
    sum_insert (show h ∉ ({u} : Finset G) by simpa using hu), sum_singleton]
  exact add_le_add_left ca _

/-- The entire overlap repair. Starting from the genuine X triple, the
actual old t path and the two price banks, produce a complete physical
EFX map or a strict, disjoint X exit buying all D heads. No pre-creation
comparison ticket, bare-supplier alternative or missing path is assumed. -/
theorem repair [Fintype I] [Fintype G] {rank : I → ℕ}
    (nn : ∀ i g, 0 ≤ v i g) (X : Six h u s a b j)
    (S : Stage D {h,u,s,a,b,j} p m t B) (C : Cone v O B W p m t h u)
    (A : Bank v W D p m h u s a b j)
    (sel : Early.PriorityMax rank (fun Q i => value v i (Q i))
      (Joint v (core8 D h u a b j)) O)
    (floor : ∀ i, value v i (O i) ≤ W i)
    (arms : (c = a ∧ e = b) ∨ (c = b ∧ e = a))
    (rk : Walk (Arrow v O) t k) (want : W k < value v k {c,u}) :
    (∃ f : OwnerMap I G, IsEFX v f) ∨
    ∃ Q r z, Exit v O B W D p t h a j Q r z := by
  have Y : Six h u s c e j := by
    rcases arms with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact X
    · exact X.reverse
  have ce : ({c,e,j} : Finset G) = {a,b,j} := by
    rcases arms with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · ext x; simp only [mem_insert, mem_singleton, or_left_comm, or_comm]
  have S' : Stage D {h,u,s,c,e,j} p m t B := by rw [ce]; exact S
  obtain ⟨σ,tr,fixed⟩ := C.mixed_path S rk (A.mixed Y arms want)
  have cc (i : I) : v i c ≤ v i h :=
    A.top i c (by rcases arms with ⟨e',_⟩|⟨e',_⟩ <;> rw [e'] <;> simp [core8])
  have ec (i : I) : v i e ≤ v i h :=
    A.top i e (by rcases arms with ⟨_,e'⟩|⟨_,e'⟩ <;> rw [e'] <;> simp [core8])
  obtain ⟨M,Z⟩ := two_mounts S' tr Y (fun i _ => A.paid i)
    (fun i => A.top i u (by simp [core8])) cc want.le
  rw [ce] at M
  have three : ({a,b,j} : Finset G).card = 3 := by
    rw [card_insert_of_notMem X.cfree, card_pair X.efree]
  have cap (i : I) (g : G) (hg : g ∈ ({a,b,j} : Finset G)) : v i g ≤ v i h := by
    apply A.top
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with eq|eq|eq <;> rw [eq] <;> simp [core8]
  have ps := (A.paid p).mono A.gain.le
  have ms := A.atM nn
  have oldp : v p h ≤ value v p {a,b} := A.oldP ▸ (A.paid p).1
  rcases centre_or_request nn M.rack three X.sfree cap ps ms
    (fun i hi => (A.privatePrice i hi).trans (M.gain i hi)) oldp A.cheapAtP
    (fun i hi => (A.P i hi).trans (M.gain i hi))
    (fun i hi => (A.lowArm i hi).trans (M.gain i hi)) with done | ⟨_,_,z,hz,gt⟩
  · exact Or.inl done
  have demand := (M.gain z hz).trans_lt gt
  have xz : InX v O p t z := by
    refine ⟨hz.1,fun rz => ?_⟩
    obtain ⟨τ,path⟩ := C.old_path S rz
    exact (not_lt_of_ge (r_exclusion S X A.three nn A.top A.paid A.gain path sel floor)) demand
  obtain ⟨r,τ,xr,src,path⟩ := C.source xz
  obtain ⟨hr,rt⟩ := C.away xr
  rcases S.shape r hr rt with hd|⟨q,bare⟩
  · obtain ⟨Q,hQ⟩ := C.exit S A.three A.paid path xr hd xz demand
    exact Or.inr ⟨Q,r,z,hQ⟩
  have strict : value v z (B z) < value v z {a,j} := by rwa [← C.newPrice z xz]
  have route := delivery_of_path (Q := switched B σ t {c,u}) C path xz
    (fun _ xi => unchanged xi fixed) strict
  have qs := C.bare_price xr bare src
  have real : switched B σ t {c,u} r = {q} := (unchanged xr fixed).trans bare
  have hj : h ≠ j := fun eq => X.hfree (by rw [eq];simp)
  exact Or.inl (bare_return nn Z.rack hr real Y.skip.1 Y.skip.2 ec
    (fun i => A.top i j (by simp [core8])) (A.top z a (by simp [core8])) hj
    (fun i hi => (qs i hi).trans (Z.gain i hi))
    (fun i hi => (A.privatePrice i hi).trans (Z.gain i hi))
    A.cheapAtP ps.1 ms route)

#print axioms repair

end
end EFXNPlusFive.CommonTopRepair

