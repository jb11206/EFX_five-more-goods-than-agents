import EFXNPlusFive.CommonOpposed

/-!
# Both low packets are sources [903]

Follow a source backwards from a last-priority row. If the low pair were
not a source, this selected origin would be the top pair or the triple.
In each case we construct the complete opposed request and its unused
physical atom. The opposed comparison then rules out either origin.
-/
namespace EFXNPlusFive.CommonJoint
open Finset Early CommonTopRepair
open EFXNPlusFive.Quartet (Walk)

variable {I G : Type*} [DecidableEq G] {v : I → G → ℝ} {C : Finset G}
  {B : I → Finset G} {rank : I → ℕ} {h u g : G} {p t m : I}

theorem Request.discarded {Z : Finset G} {w : I} (r : Request v B t g Z w)
    (fresh : g ∉ B t) : ∃ z ∈ B t, z ∉ Z := by
  by_contra! all
  have eq := eq_of_subset_of_card_le (show B t ⊆ Z from fun _ => all _) r.bound
  exact fresh (eq.symm ▸ r.new)

variable [Fintype I] [Fintype G] [DecidableEq I]
namespace Layout
variable (a : Layout v C rank B h u g p t m)
include a

theorem high_mem : h ∈ B m := by rw [a.high]; simp

theorem low_off (np : ¬ Source v B p) (l : I) (sl : Source v B l) :
    l = t ∨ l = m := by
  have hl := a.state.source_active sl
  simp only [mem_insert,mem_singleton] at hl
  exact hl.resolve_left (fun e => np (e ▸ sl))

/-- An offer at M produces a strict buyer of h+g on a path from T.
This need not be the original mixed pair that first failed. -/
theorem from_high (np : ¬ Source v B p) (sm : Source v B m) :
    Opposed v C rank {p,t,m} B h g m t {h,g} := by
  have hg : g ∈ free B := mem_free.mpr a.spare.free
  have hc : (B m).card = 2 := by rw [a.high,card_pair a.ne]
  obtain ⟨x,hx,w,req,_⟩ := a.state.offer_pair sm hc hg
  have xg : x ≠ g := fun e => a.spare.free m (e ▸ hx)
  have hn : h ≠ g := fun e => a.spare.free m (e ▸ a.high_mem)
  have hu : u ∈ B m := by rw [a.high]; simp
  have ug : u ≠ g := fun e => a.spare.free m (e ▸ hu)
  have want := req.wants.trans_le (a.top.mixed
    ((a.state.paid.active m (by simp)).2 hx) xg hn w)
  obtain ⟨r,sr,path⟩ := a.state.origin w
  have rt := (a.low_off np r sr).resolve_right (fun e => not_lt_of_ge
    (a.state.no_h_request a.top a.high_mem hg (e ▸ path)) want)
  have tm := (CommonTopMenu.distinct a.state.paid).2.2
  refine ⟨a.state,a.top,hg,by simp,by simp,tm.symm,fun l sl => (a.low_off np l sl).symm,
    ?_,?_,(card_pair hn).ge,?_,.inl (by simp),⟨u,hu,by simp [a.ne.symm,ug]⟩,
    w,rt ▸ path,want⟩
  · intro l hl lm lt
    simp only [mem_insert,mem_singleton] at hl
    exact (hl.resolve_right (not_or.mpr ⟨lt,lm⟩)).symm ▸ a.pair
  · exact insert_subset (mem_insert_of_mem a.high_mem) (singleton_subset_iff.mpr (mem_insert_self _ _))
  exact pair_guard (insert_subset a.top.label (singleton_subset_iff.mpr a.spare.mem))
    (card_pair hn) a.state.paid.paid

/-- The fresh request from T cannot be a mixed pair, since then the
M-origin buyer would strictly want h+g. Its discarded atom is exhibited,
not inferred from a count of empty slots. -/
theorem from_triple (np : ¬ Source v B p) (st : Source v B t) :
    ∃ Z, Z.card = 3 ∧ Opposed v C rank {p,t,m} B h g t m Z := by
  have hg : g ∈ free B := mem_free.mpr a.spare.free
  have ht : t ∈ ({p,t,m} : Finset I) := by simp
  obtain ⟨Z,w,req⟩ := a.state.get_request st hg
  obtain ⟨r,sr,path⟩ := a.state.origin w
  have rm := (a.low_off np r sr).resolve_left (fun e => not_lt_of_ge
    (a.state.no_local ht a.spare.mem a.spare.free req.localSub req.size
      req.protectedHeads (e ▸ path)) req.wants)
  have mw : Walk (Arc v B) m w := rm ▸ path
  have size : Z.card = 3 := by
    by_contra ne
    have upper := req.bound.trans_eq a.triple
    have lower := req.size
    obtain ⟨x,hx,_,eq⟩ := req.pair (by omega)
    exact a.state.mixed_not_m a.top a.high_mem hg ht hx (eq ▸ req.wants) mw
  have tm := (CommonTopMenu.distinct a.state.paid).2.2
  refine ⟨Z,size,a.state,a.top,hg,ht,by simp,tm,a.low_off np,?_,req.localSub,req.size,
    req.protectedHeads,.inr a.high_mem,req.discarded (a.spare.free t),w,mw,req.wants⟩
  intro l hl lt lm
  simp only [mem_insert,mem_singleton] at hl
  exact (hl.resolve_right (not_or.mpr ⟨lt,lm⟩)).symm ▸ a.pair

theorem pair_source : Source v B p := by
  by_contra np
  obtain ⟨d,_,hd⟩ := exists_max_image (univ : Finset I) rank ⟨p,mem_univ p⟩
  have last : ∀ l, rank l ≤ rank d := fun l => hd l (mem_univ _)
  obtain ⟨r,sr,path⟩ := a.state.origin d
  rcases a.low_off np r sr with rt|rm
  · subst r
    obtain ⟨_,_,o⟩ := a.from_triple np sr
    exact o.forbidden last path
  subst r
  exact (a.from_high np sr).forbidden last path

/-- [903] Both actual low packets are sources. The same mixed buyer
strictly wants the high offer and is reached from neither other packet. -/
theorem low_sources :
    Source v B p ∧ Source v B t ∧
      ∃ x ∈ B p, ∃ w, Walk (Arc v B) t w ∧ ¬ Walk (Arc v B) p w ∧
        ¬ Walk (Arc v B) m w ∧ value v w (B w) < value v w {x,g} ∧
          value v w (B w) < value v w {h,g} := by
  have ps := a.pair_source
  obtain ⟨r,hr,rp,rm,rs,x,hx,w,req,path,offp,offm,want⟩ :=
    a.state.low_offer a.top a.high_mem ps a.pair (mem_free.mpr a.spare.free)
  simp only [mem_insert,mem_singleton] at hr
  have rt := (hr.resolve_left rp).resolve_right rm
  subst r
  exact ⟨ps,rs,x,hx,w,path,offp,offm,req.wants,want⟩

end Layout

/-- The complete common-h pre-pad reduction, for an arbitrary injective
priority selected on the fixed physical core. -/
theorem low_sources_or_exit {P : Finset I} (nn : ∀ i z, 0 ≤ v i z)
    (pos : ∀ i z, z ∈ C → 0 < v i z)
    (hex : Fintype.card G = Fintype.card I + 5) (top : Highest v C h)
    (start : PaidThree v C P B) (rank : I → ℕ) (inj : Function.Injective rank) :
    (∃ a : OwnerMap I G, IsEFX v a) ∨ (∃ C' P' B', PaidFour v C' P' B') ∨
    ∃ Q u g p t m, Layout v C rank Q h u g p t m ∧ Source v Q p ∧ Source v Q t ∧
      ∃ x ∈ Q p, ∃ w, Walk (Arc v Q) t w ∧ ¬ Walk (Arc v Q) p w ∧
        ¬ Walk (Arc v Q) m w ∧ value v w (Q w) < value v w {x,g} ∧
          value v w (Q w) < value v w {h,g} := by
  rcases layout_or_exit nn pos hex top start rank inj with done|four|⟨Q,u,g,p,t,m,a⟩
  · exact .inl done
  · exact .inr (.inl four)
  exact .inr (.inr ⟨Q,u,g,p,t,m,a,a.low_sources⟩)

#print axioms Layout.low_sources
#print axioms low_sources_or_exit
end EFXNPlusFive.CommonJoint
