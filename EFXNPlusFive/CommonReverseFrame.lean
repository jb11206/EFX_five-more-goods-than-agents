import EFXNPlusFive.CommonTray

/-!
# Centre tests and moving-source returns [1466]

At one centre p the named private label w is seated. At m the last
triple A is available. If a bare label moves, decide *where* to expose
it using the two centre prices; every noncentre keeps its paid floor.
The high-ticket case is settled by the same physical split, without a
separate Pareto comparison.
-/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk Clear Route)
variable {I G : Type*} [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {Q : I → Finset G} {C A D : Finset G} {h w z b x : G}
  {r m p i k : I} {τ : Equiv.Perm I}

structure Frame (v : I → G → ℝ) (C A D : Finset G) (h w : G)
    (Q : I → Finset G) (p m : I) : Prop extends Tray v C A D h Q m where
  pm : p ≠ m
  priv : Q p = {w}
  atP : Covers v h D p (v p w)
  atM : Covers v h D m (v m w)
  outside : ∀ i, i ≠ p → i ≠ m →
    Covers v h D i (value v i (Q i)) ∧ v i w ≤ value v i (Q i)
  no : ¬ ∃ f : OwnerMap I G, IsEFX v f

def cut (Q : I → Finset G) (m : I) (b : G) :=
  swapIn Q m ((Q m).erase b)

structure Fired (v : I → G → ℝ) (Q : I → Finset G) (p m r : I)
    (b : G) (τ : Equiv.Perm I) : Prop where
  root : τ p = p
  moved : τ m = r
  paid : ∀ i, i ≠ p → i ≠ m → value v i (Q i) ≤ value v i (cut Q m b (τ i))

namespace Frame
variable (s : Frame v C A D h w Q p m)
include s

theorem centre_test :
    Heads v p A (v p w) ∧ Heads v m A (v m w) := by
  have keep (i : I) (ip : i ≠ p) (im : i ≠ m) := s.outside i ip im
  constructor
  · intro z hz
    apply le_of_not_gt
    intro high
    apply s.no
    apply s.finish_split s.pm hz s.priv (Equiv.swap p m)
    intro i
    by_cases ip : i = p
    · rw [ip,Equiv.swap_apply_left,divided_m s.pm,s.whole]
      exact ⟨s.atP.mono high.le,high.le⟩
    by_cases im : i = m
    · rw [im,Equiv.swap_apply_right,divided_r,s.priv]
      have more := atom_le s.nn m (show w ∈ insert z ({w} : Finset G) by simp)
      exact ⟨s.atM.mono more,more⟩
    rw [Equiv.swap_apply_of_ne_of_ne ip im,divided_off ip im]
    exact keep _ ip im
  intro z hz
  apply le_of_not_gt
  intro high
  apply s.no
  apply s.finish_split s.pm hz s.priv (Equiv.refl I)
  intro i
  rw [Equiv.refl_apply]
  by_cases ip : i = p
  · rw [ip,divided_r,s.priv]
    have more := atom_le s.nn p (show w ∈ insert z ({w} : Finset G) by simp)
    exact ⟨s.atP.mono more,more⟩
  by_cases im : i = m
  · rw [im,divided_m s.pm,s.whole]
    exact ⟨s.atM.mono high.le,high.le⟩
  rw [divided_off ip im]; exact keep _ ip im

/-- If the last triple itself is paid outside, p can take it intact. -/
theorem final_menu (paid : ∀ i, i ≠ p → i ≠ m → Heads v i A (value v i (Q i)))
    (atp : Covers v h D p (value v p A)) : False := by
  apply s.no
  apply s.finish (Equiv.swap p m)
  intro i
  by_cases ip : i = p
  · rw [ip,Equiv.swap_apply_left,s.whole]
    exact ⟨atp,self_heads s.nn _ _⟩
  by_cases im : i = m
  · rw [im,Equiv.swap_apply_right,s.priv]
    simpa only [value,sum_singleton] using And.intro s.atM s.centre_test.2
  rw [Equiv.swap_apply_of_ne_of_ne ip im]
  exact ⟨(s.outside _ ip im).1, paid _ ip im⟩

/-- A displaced source covering w at m can be given there. Keep w
padded at p; this works for the high active ticket as well as a bare. -/
theorem send_m (hb : b ∈ A) (rm : r ≠ m) (rp : r ≠ p)
    (f : Fired v Q p m r b τ) (high : v m w ≤ value v m (Q r)) : False := by
  apply s.no
  apply s.finish_split s.pm hb s.priv τ
  intro i
  by_cases ip : i = p
  · rw [ip,f.root,divided_r,s.priv]
    have more := atom_le s.nn p (show w ∈ insert b ({w} : Finset G) by simp)
    exact ⟨s.atP.mono more,more⟩
  by_cases im : i = m
  · rw [im,f.moved,divided_off rp rm]
    exact ⟨s.atM.mono high,high⟩
  have off : τ i ≠ p := fun eq => ip (τ.injective (eq.trans f.root.symm))
  have gain := f.paid _ ip im
  rw [divided,swapIn_off _ off]
  obtain ⟨meter,cap⟩ := s.outside _ ip im
  exact ⟨meter.mono gain,cap.trans gain⟩

/-- A cheap source which p can afford to take is padded at p. The
private label goes bare at m. The other moved receipts are unchanged. -/
theorem send_p (hb : b ∈ A) (rm : r ≠ m)
    (f : Fired v Q p m r b τ) (bare : Q r = {z})
    (guard : ∀ i, i ≠ p → i ≠ m → v i z ≤ value v i (Q i))
    (low : v m z ≤ v m w) (high : Covers v h D p (v p z)) : False := by
  apply s.no
  apply s.finish_split rm hb bare ((Equiv.swap p m).trans τ)
  intro i
  rw [Equiv.trans_apply]
  by_cases ip : i = p
  · rw [ip,Equiv.swap_apply_left,f.moved,divided_r,bare]
    have more := atom_le s.nn p (show z ∈ insert b ({z} : Finset G) by simp)
    exact ⟨high.mono more,more⟩
  by_cases im : i = m
  · rw [im,Equiv.swap_apply_right,f.root,divided_off _ s.pm,s.priv]
    · simpa only [value,sum_singleton] using And.intro s.atM low
    intro eq
    exact s.pm (τ.injective (f.root.trans (eq.trans f.moved.symm)))
  have off : τ i ≠ r := fun eq => im (τ.injective (eq.trans f.moved.symm))
  have gain := f.paid _ ip im
  rw [Equiv.swap_apply_of_ne_of_ne ip im,divided,swapIn_off _ off]
  exact ⟨(s.outside _ ip im).1.mono gain,(guard _ ip im).trans gain⟩

theorem keep_source (hx : x ∈ A) (rm : r ≠ m) (rp : r ≠ p)
    (bare : Q r = {z}) (guard : ∀ i, i ≠ p → i ≠ m → v i z ≤ value v i (Q i))
    (low : v m z ≤ v m w) (afford : v p z ≤ value v p (A.erase x))
    (prior : Covers v h D p (value v p (A.erase x))) : False := by
  apply s.no
  apply s.finish_split rm hx bare (Equiv.swap p m)
  intro i
  by_cases ip : i = p
  · rw [ip,Equiv.swap_apply_left,divided_m rm,s.whole]
    exact ⟨prior,afford⟩
  by_cases im : i = m
  · rw [im,Equiv.swap_apply_right,divided_off rp.symm s.pm,s.priv]
    simpa only [value,sum_singleton] using And.intro s.atM low
  rw [Equiv.swap_apply_of_ne_of_ne ip im]
  have gain : value v i (Q i) ≤ value v i (divided Q m r x i) := by
    by_cases ir : i = r
    · rw [ir,divided_r]; exact mono_value s.nn _ (subset_insert _ _)
    rw [divided_off ir im]
  exact ⟨(s.outside _ ip im).1.mono gain,(guard _ ip im).trans gain⟩

theorem source_return (hb : b ∈ A) (hx : x ∈ A)
    (rm : r ≠ m) (rp : r ≠ p) (f : Fired v Q p m r b τ)
    (source : v m w ≤ value v m (Q r) ∨
      ∃ z, Q r = {z} ∧ ∀ i, i ≠ p → i ≠ m → v i z ≤ value v i (Q i))
    (prior : Covers v h D p (value v p (A.erase x))) : False := by
  rcases source with high|⟨z,bare,guard⟩
  · exact s.send_m hb rm rp f high
  rcases le_total (v m w) (v m z) with high|low
  · apply s.send_m hb rm rp f
    rw [bare]; simpa only [value,sum_singleton] using high
  rcases le_total (v p z) (value v p (A.erase x)) with cheap|high
  · exact s.keep_source hx rm rp bare guard low cheap prior
  exact s.send_p hb rm f bare guard low (prior.mono high)

end Frame

omit [Fintype G] in
/-- Put the newly cut packet at a strict path terminal and send the
source to the centre. The permutation preserves both protected centres
off the final two-slot transposition. -/
theorem fired_of_route {R : I → I → Prop} {ρ : Equiv.Perm I}
    (route : Route R r k ρ) (edge : ∀ i j, R i j → Arc v Q i j)
    (fixp : ρ p = p) (fixm : ρ m = m) (rp : r ≠ p) (pm : p ≠ m)
    (bid : value v k (Q k) ≤ value v k ((Q m).erase b)) :
    ∃ τ, Fired v Q p m r b τ := by
  let τ := ρ.trans (Equiv.swap r m)
  have endk : τ k = m := by simp [τ,route.endslot]
  refine ⟨τ,by simp [τ,fixp,Equiv.swap_apply_of_ne_of_ne rp.symm pm],
    by simp [τ,fixm],?_⟩
  intro i _ im
  by_cases ik : i = k
  · rw [ik,endk,cut,swapIn_self]
    exact bid
  have ir : ρ i ≠ r := fun eq => ik (ρ.injective (eq.trans route.endslot.symm))
  have off : ρ i ≠ m := fun eq => im (ρ.injective (eq.trans fixm.symm))
  have same : τ i = ρ i := Equiv.swap_apply_of_ne_of_ne ir off
  rw [same,cut,swapIn_off _ off]
  rcases route.loose _ ik with eq|step
  · rw [eq]
  exact le_of_lt (edge _ _ step)

#print axioms Frame.source_return
#print axioms fired_of_route
end EFXNPlusFive.CommonOutside
