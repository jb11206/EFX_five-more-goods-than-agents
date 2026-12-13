import EFXNPlusFive.CommonTopResidual

/-!
# Direct last-active suffix argument for the [917] price cut

The comparison needed for [980] does not require an abstract Hall class.
Two physical old paths suffice. A terminal can receive less than its old
utility: at that seat we check every new head at the new price directly.
-/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint

noncomputable section
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z : G} {σ τ : Equiv.Perm I}

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem route_end {R : I → I → Prop} (path : Route R p k σ) :
    Walk R p k := by
  by_cases kp : k = p
  · rw [kp]
  exact (path.along _ (fun f => kp (f.symm.trans path.endslot))).1

omit [DecidableEq I] [DecidableEq G] [Fintype G] in
/-- Two paths in the old graph. Unlike an arbitrary simultaneous shuffle,
the two specified paths really avoid the third active slot m. -/
theorem combine (clr : Clear (Arrow v O)) (first : Route (Arrow v O) p k σ)
    (second : Route (Arrow v O) t j τ) (sep : ¬ Walk (Arrow v O) t k)
    (fm : σ m = m) (gm : τ m = m) :
    ∃ ρ : Equiv.Perm I, ρ k = p ∧ ρ j = t ∧ ρ m = m ∧
      ∀ i, i ≠ k → i ≠ j → value v i (O i) ≤ value v i (O (ρ i)) := by
  have fk : τ k = k := by
    by_contra n
    exact sep (second.along _ n).1
  have ft : σ t = t := by
    by_contra n
    exact sep (first.along _ n).2
  refine ⟨τ.trans σ,by simp [fk,first.endslot],by simp [second.endslot,ft],
    by simp [gm,fm],?_⟩
  intro a ak aj
  change value v a (O a) ≤ value v a (O (σ (τ a)))
  rcases second.loose a aj with eq|edge
  · rw [eq]
    rcases first.loose a ak with eq'|edge'
    · rw [eq']
    · exact le_of_lt edge'
  have ne : τ a ≠ a := fun f => no_loop clr .refl (f ▸ edge)
  have stayed : σ (τ a) = τ a := by
    by_contra n
    have moved : τ (τ a) ≠ τ a := fun f => ne (τ.injective f)
    exact sep ((second.along _ moved).1.trans (first.along _ n).2)
  rw [stayed]
  exact le_of_lt edge

/-- The two terminals and the unused active e may all have exceptional
new prices. Each buys the true menu heads, and other rows retain W. -/
theorem duet (nn : ∀ i g, 0 ≤ v i g) (U : PaidThree v C {r,t,e} O)
    (S : Parts C P T H) (old : ∀ i, Buys v P T H i (value v i (O i)))
    (clr : Clear (Arrow v O)) (first : Route (Arrow v O) r k σ)
    (second : Route (Arrow v O) t j τ) (sep : ¬ Walk (Arrow v O) t k)
    (fe : σ e = e) (ge : τ e = e)
    (payk : Buys v P T H k (value v k P)) (payj : Buys v P T H j (value v j T))
    (paye : Buys v P T H e (value v e H)) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  obtain ⟨ρ,fk,fj,ee,other⟩ := combine clr first second sep fe ge
  obtain ⟨rt,re,te⟩ := distinct U
  apply board_finish nn U S ρ
  intro a
  by_cases ak : a = k
  · subst a; simpa [board,fk] using payk
  by_cases aj : a = j
  · subst a; simpa [board,fj,rt.symm] using payj
  by_cases ae : a = e
  · subst a; simpa [board,ee,re.symm,te.symm] using paye
  have nr : ρ a ≠ r := fun eq => ak (ρ.injective (eq.trans fk.symm))
  have nt : ρ a ≠ t := fun eq => aj (ρ.injective (eq.trans fj.symm))
  have ne : ρ a ≠ e := fun eq => ae (ρ.injective (eq.trans ee.symm))
  simp only [board,ite_eq_right nr,ite_eq_right nt,ite_eq_right ne]
  exact (old a).mono (other a ak aj)

omit [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G] in
theorem stationary (R : I → I → Prop) (l : I) : Route R l l (Equiv.refl I) :=
  ⟨rfl,fun _ _ => Or.inl rfl,fun _ h' => (h' rfl).elim⟩

/-- The first terminal chooses between T and H. Either its purchase
finishes by two actual paths, or an exposed P head is dearer than both. -/
theorem forced_head (nn : ∀ i g, 0 ≤ v i g) (U : PaidThree v C {r,t,e} O)
    (S : Parts C P T H) (old : ∀ i, Buys v P T H i (value v i (O i)))
    (clr : Clear (Arrow v O)) (first : Route (Arrow v O) r k σ)
    (second : Route (Arrow v O) t j τ) (sep : ¬ Walk (Arrow v O) t k)
    (fe : σ e = e) (ge : τ e = e) (bid : value v j (O j) ≤ value v j H)
    (tt : O t ⊆ T) (paye : Buys v P T H e (value v e P))
    (no : ¬ ∃ f : OwnerMap I G, IsEFX v f) :
    ∃ x ∈ P, max (value v k T) (value v k H) < value v k (P.erase x) := by
  by_contra miss
  have pk : Heads v k P (max (value v k T) (value v k H)) :=
    fun x hx => le_of_not_gt (fun high => miss ⟨x,hx,high⟩)
  apply no
  rcases le_total (value v k T) (value v k H) with th|ht
  · rw [max_eq_right th] at pk
    exact duet nn U S.reverse (fun i => (old i).reverse) clr first
      (stationary _ t) sep fe rfl
      ⟨self_heads nn k H,heads_of_ge nn th,pk⟩
      ((old t).mono (mono_value nn t tt)).reverse paye.reverse
  · rw [max_eq_left ht] at pk
    exact duet nn U S.reverse.swap (fun i => (old i).reverse.swap) clr first
      second sep fe ge ⟨self_heads nn k T,heads_of_ge nn ht,pk⟩
      ((old j).mono bid).reverse.swap paye.reverse.swap

#print axioms duet
#print axioms forced_head

/-- The left vacancy is a p or m origin; the other of those two
is untouched. A shorter suffix suffices even if the original p path
visited m. -/
def Order (p m r e : I) : Prop := (r = p ∧ e = m) ∨ (r = m ∧ e = p)

omit [DecidableEq G] [Fintype I] [Fintype G] in
theorem Order.paid (order : Order p m r e) (U : PaidThree v C {p,t,m} O) :
    PaidThree v C {r,t,e} O := by
  rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact U
  have eq : ({r,t,e} : Finset I) = {e,t,r} := by
    ext i; simp only [mem_insert,mem_singleton,or_comm,or_left_comm]
  rwa [eq]

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem suffix (outside : ¬ Walk (Arrow v O) t k) :
    ∃ r e σ, Order p m r e ∧ Route (Arrow v O) r k σ ∧ σ e = e := by
  by_cases mk : Walk (Arrow v O) m k
  · obtain ⟨ρ,hρ⟩ := route L.trial.clear mk
    refine ⟨m,p,ρ,Or.inr ⟨rfl,rfl⟩,hρ,?_⟩
    by_contra n
    exact (distinct L.paid).2.1.symm (L.psource.no_entry (hρ.along p n).1)
  have pk := (L.origins k).resolve_right (fun x => x.elim outside mk)
  obtain ⟨ρ,hρ⟩ := route L.trial.clear pk
  refine ⟨p,m,ρ,Or.inl ⟨rfl,rfl⟩,hρ,?_⟩
  by_contra n
  exact mk (hρ.along m n).2

theorem third_avoided (order : Order p m r e)
    (path : Route (Arrow v O) t j τ) (want : value v j (O j) < value v j {h,g}) :
    τ e = e := by
  by_contra ne
  rcases order with ⟨_,em⟩|⟨_,ep⟩
  · exact not_lt_of_ge (L.shut_m j (em ▸ (path.along e ne).2)) want
  · exact (distinct L.paid).1.symm (L.psource.no_entry (ep ▸ (path.along e ne).1))

theorem other_earns (order : Order p m r e)
    (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i)) :
    Buys v (insert u (O p)) (O t) {h,g} e (value v e (insert u (O p))) := by
  rcases order with ⟨_,em⟩|⟨_,ep⟩
  · rw [em]
    obtain ⟨y,_,high⟩ := (L.first_cut mixed).2.1
    have bound := high.le.trans (mono_value L.trial.nn m (erase_subset y (insert u (O p))))
    exact ⟨self_heads L.trial.nn m _,heads_of_ge L.trial.nn ((le_max_left _ _).trans bound),
      heads_of_ge L.trial.nn ((le_max_right _ _).trans bound)⟩
  rw [ep]
  have high := mono_value L.trial.nn p (subset_insert u (O p))
  exact ⟨self_heads L.trial.nn p _,fun y hy => (L.paid.efx p t y hy).trans high,
    pair_heads L.trial.nn ((L.paid.paid p h L.highest.label).trans high)
      ((L.paid.paid p g L.spare.mem).trans high)⟩

theorem E_menu (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (i : I) : Buys v (insert u (O p)) (O t) {h,g} i (value v i (O i)) :=
  ⟨pad_heads L.trial.nn L.pair (L.psource i) (mixed i),L.paid.efx i t,
    pair_heads L.trial.nn (L.paid.paid i h L.highest.label) (L.paid.paid i g L.spare.mem)⟩

/-- Every row outside the original t cone pays strictly more for some
physical head of E than it does for T and h+g. This includes *all*
strict alternate buyers. No Hall/parallel-class premise is required. -/
theorem outside_price (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (outside : ¬ Walk (Arrow v O) t k) :
    ∃ x ∈ insert u (O p), max (value v k (O t)) (value v k {h,g}) <
      value v k ((insert u (O p)).erase x) := by
  obtain ⟨r,e,σ,order,first,fe⟩ := L.suffix outside
  obtain ⟨j,tj,want⟩ := L.buyer
  obtain ⟨τ,second⟩ := route L.trial.clear tj
  exact forced_head L.trial.nn (order.paid L.paid) L.pad_parts (L.E_menu mixed)
    L.trial.clear first second outside fe (L.third_avoided order second want) want.le
    (Subset.refl _) (L.other_earns order mixed) L.trial.no

/-- E or M covers all heads of the disputed alternate at its strict
buyer. The conclusion is a genuine price comparison before any shift. -/
theorem old_pair_bound
    (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (outside : ¬ Walk (Arrow v O) t k) :
    max (value v k (O t)) (value v k {h,g}) <
      max (value v k (O p)) (value v k (O m)) := by
  obtain ⟨x,hx,high⟩ := L.outside_price mixed outside
  refine high.trans_le (pad_heads L.trial.nn L.pair (le_max_left _ (value v k (O m))) ?_ x hx)
  intro y hy
  have cap := L.highest.best k y ((L.paid.active p (by simp)).2 hy)
  have more := major_pair L.trial.nn L.hu cap
  rw [← L.topPair] at more
  exact more.trans (le_max_right _ _)

theorem D_heads (hz : z ∈ O t) (k : I) :
    Heads v k (insert g ((O t).erase z)) (max (value v k (O t)) (value v k {h,g})) := by
  refine pad_heads L.trial.nn ?_
    ((mono_value L.trial.nn k (erase_subset z (O t))).trans (le_max_left _ _)) ?_
  · rw [card_erase_of_mem hz,L.triple]
  · intro y hy
    have cap := L.highest.best k y ((L.paid.active t (by simp)).2 (mem_erase.mp hy).2)
    exact (major_pair L.trial.nn L.hg cap).trans (le_max_right _ _)

theorem strict_buyers
    (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hz : z ∈ O t) (bid : value v k (O k) < value v k (insert g ((O t).erase z))) :
    (∃ x ∈ insert u (O p), max (value v k (O t)) (value v k {h,g}) <
      value v k ((insert u (O p)).erase x)) ∧
    (v k h < max (value v k (O p)) (value v k (O m))) ∧
    (∀ y ∈ insert g ((O t).erase z), value v k ((insert g ((O t).erase z)).erase y) <
      max (value v k (O p)) (value v k (O m))) := by
  have outside := (L.alternate_prices mixed hz bid).1
  have lower := L.old_pair_bound mixed outside
  have hpaid := atom_le L.trial.nn k (show h ∈ ({h,g} : Finset G) by simp)
  exact ⟨L.outside_price mixed outside,(hpaid.trans (le_max_right _ _)).trans_lt lower,
    fun y hy => (L.D_heads hz k y hy).trans_lt lower⟩

/-- The exact [908] t obstruction now holds for *either* origin, and
in particular for a p path which runs through m. -/
theorem any_obstruction
    (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hz : z ∈ O t) (bid : value v k (O k) < value v k (insert g ((O t).erase z))) :
    value v t {h,z} < value v t ((O t).erase z) ∨
      ∃ y ∈ insert u (O p), value v t {h,z} < value v t ((insert u (O p)).erase y) := by
  have outside := (L.alternate_prices mixed hz bid).1
  obtain ⟨r,e,σ,order,path,fe⟩ := L.suffix outside
  have gp := (L.first_cut mixed).2.2
  have htz := L.not_top hz
  have old (i : I) : Buys v (insert g ((O t).erase z)) {h,z} (insert u (O p)) i
      (value v i (O i)) :=
    ⟨L.alternate_guard gp hz i,
      pair_heads L.trial.nn (L.paid.paid i h L.highest.label)
        (L.paid.paid i z ((L.paid.active t (by simp)).2 hz)),
      pad_heads L.trial.nn L.pair (L.psource i) (mixed i)⟩
  have paye : Buys v (insert g ((O t).erase z)) {h,z} (insert u (O p)) e
      (value v e (insert u (O p))) := by
    rcases order with ⟨_,em⟩|⟨_,ep⟩
    · rw [em];exact L.head_at_m mixed hz
    rw [ep];exact (old p).mono (mono_value L.trial.nn p (subset_insert _ _))
  by_cases big : value v t {h,z} < value v t ((O t).erase z)
  · exact Or.inl big
  right
  by_contra no
  have q : Heads v t (insert u (O p)) (value v t {h,z}) :=
    fun y hy => le_of_not_gt (fun h' => no ⟨y,hy,h'⟩)
  apply L.trial.no
  apply duet L.trial.nn (order.paid L.paid) (crossed L.pad_parts hz L.hg) old
    L.trial.clear path (stationary _ t) outside fe rfl ((old k).mono bid.le) _ paye
  refine ⟨pad_heads L.trial.nn ?_ (le_of_not_gt big) ?_,self_heads L.trial.nn t _,q⟩
  · rw [card_erase_of_mem hz,L.triple]
  · intro y hy
    have cap := L.highest.best t y ((L.paid.active t (by simp)).2 (mem_erase.mp hy).2)
    apply (major_pair L.trial.nn L.hg cap).trans
    have cheap := (L.spare_prices gp).1 z hz
    simp only [value,sum_insert (show h ∉ ({g} : Finset G) by simpa using L.hg),
      sum_insert (show h ∉ ({z} : Finset G) by simpa using htz),sum_singleton]
    exact add_le_add_right cheap _

theorem any_t_price
    (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (hz : z ∈ O t) (bid : value v k (O k) < value v k (insert g ((O t).erase z))) :
    v t h < value v t ((O t).erase z) := by
  apply lt_of_not_ge
  intro low
  have old : value v t (O t) ≤ value v t {h,z} := by
    have total : value v t (O t) = v t z + value v t ((O t).erase z) := by
      simpa only [value,insert_erase hz] using
        (sum_insert (notMem_erase z (O t)) (f := v t))
    rw [total,add_comm]
    have sum : value v t {h,z} = v t h + v t z := by
      simp only [value,sum_insert (show h ∉ ({z} : Finset G) by simpa using L.not_top hz),
        sum_singleton]
    rw [sum]; exact add_le_add_left low _
  rcases L.any_obstruction mixed hz bid with over|⟨y,hy,over⟩
  · exact not_lt_of_ge ((L.paid.efx t t z hz).trans old) over
  · exact not_lt_of_ge ((pad_heads L.trial.nn L.pair (L.psource t) (mixed t) y hy).trans old) over

end TwoLow

#print axioms TwoLow.outside_price
#print axioms TwoLow.strict_buyers
#print axioms TwoLow.any_t_price

end
end EFXNPlusFive.CommonTopMenu

