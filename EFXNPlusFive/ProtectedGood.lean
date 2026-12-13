import EFXNPlusFive.ProtectedStop
import EFXNPlusFive.CommonTopRepair

/-! A good-active paired source supplies a real paired predecessor.
The reserve price decides which physical return to use if there is
no strict mixed request. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet EFXNPlusFive.CommonTopRepair

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {ρ b : I} {B : I → Finset G}
variable {h c d : G} {p : I → ℕ}

/-- A good d-continuation implies a strict c-request on the original
source packet at some actual nonreserve row. -/
theorem good_request (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (hb : PairSource v ρ B b) (good : Good v ρ B h d b) :
    ∃ x t, t ≠ ρ ∧ Request v B c x b t := by
  classical
  by_contra! nonereq
  obtain ⟨x,y,xy,eb⟩ := card_eq_two.mp hb.2.2
  have hx : x ∈ B b := by rw [eb]; exact mem_insert_self ..
  have hy : y ∈ B b := by rw [eb]; simp
  obtain ⟨xc,yc,_,_,xnc,ync,_,_⟩ := s.pair_info hb.1 eb xy
  let Q : Finset G := {x,y,c}
  let P : Finset G := {h,d}
  have hρ : v ρ h ≤ value v ρ P := in_packet nn ρ (by simp [P])
  have qhead (i : I) (hi : i ≠ ρ) : Heads v i Q (value v i (B i)) := by
    intro g hg
    simp only [Q,mem_insert,mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · have hly : value v i {y,c} ≤ value v i (B i) :=
        le_of_not_gt (fun h => nonereq y i hi ⟨hy,h⟩)
      simpa [Q,xy,xnc] using hly
    · have hlx : value v i {x,c} ≤ value v i (B i) :=
        le_of_not_gt (fun h => nonereq x i hi ⟨hx,h⟩)
      simpa [Q,erase_insert_of_ne xy,ync] using hlx
    · simpa [Q,erase_insert_of_ne xnc,erase_insert_of_ne ync,eb] using
        source_pays hb.2.1 hb.1 i hi
  have qpaid (i : I) : value v i (B b) ≤ value v i Q :=
    mono_value nn i (by rw [eb]; simp [Q])
  have bal (g : G) : mark P g + mark Q g = bit h g + mark (B b) g + bit c g + bit d g := by
    rw [show P = {h,d} from rfl,show Q = {x,y,c} from rfl,
      mark_two s.flip.ch.symm,mark_three xy xnc ync,eb,mark_two xy]
    omega
  apply no
  by_cases hp : Heads v ρ Q (value v ρ P)
  · refine s.fill1 nn (o.clear s) hb.1 hb.1
      (show Walk (Edge v ρ B) b b from .refl) hρ (qpaid b) bal
      (s.safe_pair hρ s.peak.1 s.pd s.flip.ch.symm) ?_
    intro i g hg
    by_cases hi : i = ρ
    · subst i; simpa [cost] using hp g hg
    · simpa [cost,hi] using qhead i hi g hg
  · unfold Heads at hp
    push Not at hp
    obtain ⟨r,hr,hbad⟩ := hp
    have hrQ : v ρ h ≤ value v ρ Q :=
      hρ.trans (hbad.le.trans (mono_value nn ρ (erase_subset r Q)))
    have safeQ : Safe v (cost v ρ B Q) Q := by
      intro i g hg
      by_cases hi : i = ρ
      · subst i
        simpa [cost] using mono_value nn ρ (erase_subset g Q)
      · simpa [cost,hi] using qhead i hi g hg
    have direct {z : I} (zn : z ≠ ρ) (bz : Walk (Edge v ρ B) b z)
        (wz : value v z (B z) ≤ value v z P) : ∃ o : OwnerMap I G, IsEFX v o :=
      s.fill1 nn (o.clear s) hb.1 zn bz hrQ wz (fun g => by rw [add_comm]; exact bal g)
        safeQ (s.safe_pair hrQ s.peak.1 s.pd s.flip.ch.symm)
    rcases good with ⟨z,zn,bz,wz⟩ | ⟨j,u,z,hj,zn,bz,hu,hin⟩
    · exact direct zn bz wz.le
    obtain ⟨hm,wz⟩ := hu
    obtain ⟨w,uw,ej⟩ := named_pair hj hm
    obtain ⟨uc,wc,_,wh,_,_,ud,_⟩ := s.pair_info hj.1 ej uw
    rcases hin with hbuyer | hslot
    · apply direct zn bz
      rw [v_two _ _ ud] at wz
      rw [show P = {h,d} from rfl,v_two _ _ s.flip.ch.symm]
      exact wz.le.trans (add_le_add hbuyer le_rfl)
    have jb : j ≠ b := fun he => (o.no_self s.flip hj.1 zn ej uw wz) (he.symm ▸ bz)
    have hpj : value v j (B j) ≤ value v j {h,w} := by
      rw [ej,v_two _ _ uw,v_two _ _ wh.symm]
      exact add_le_add hslot le_rfl
    refine s.fill2 nn (o.clear s) hb.1 hj.1 zn hj.1 bz
      (show Walk (Edge v ρ B) j j from .refl)
      (o.no_self s.flip hj.1 zn ej uw wz) hrQ wz.le hpj ?_ safeQ
      (s.safe_pair hrQ uc s.pd ud) (s.safe_pair hrQ s.peak.1 wc wh.symm)
    intro g
    rw [show Q = {x,y,c} from rfl,mark_three xy xnc ync,eb,ej,mark_two xy,
      mark_two uw,mark_two ud,mark_two wh.symm]
    omega

/-- The selected mixed buyer has some paired origin, since a bare
origin would have given a complete physical return. -/
theorem good_predecessor (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ o : OwnerMap I G, IsEFX v o)
    (hb : PairSource v ρ B b) (good : Good v ρ B h d b) :
    ∃ a, Mixed v ρ B c a b := by
  obtain ⟨x,t,ht,req⟩ := good_request s o nn no hb good
  obtain ⟨a,an,src,path⟩ := ordinary_origin (o.clear s) ht
  rcases s.form a an with ⟨q,qn,qa⟩ | ⟨hp,_⟩
  · exact (good_blocks_bare s o nn no an src qa qn hb ht path req good).elim
  · exact ⟨a,⟨an,src,hp⟩,hb,x,t,ht,path,req⟩

omit [Fintype I] [Fintype G] [DecidableEq I] in
/-- A real paired request makes its origin active in that colour,
whether or not the active comparison is good. -/
theorem mixed_active {a b : I} (hreq : Mixed v ρ B c a b) : Active v ρ B h c a := by
  obtain ⟨_,hb,x,t,ht,path,req⟩ := hreq
  exact Or.inr ⟨b,x,t,hb,ht,path,req⟩

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem walk_away {i j : I} (w : Walk (Edge v ρ B) i j) (hi : i ≠ ρ) : j ≠ ρ := by
  cases w with
  | refl => exact hi
  | tail _ e => exact e.2.1

/-- One alternating step; when no further paired predecessor exists,
the actual last request has both bad-price inequalities. -/
theorem step (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ u : OwnerMap I G, IsEFX v u)
    {a b : I} (e : Mixed v ρ B c a b) (cont : Active v ρ B h d b) :
    (∃ t x y, Stop v ρ B h c d x y a b t) ∨
      (∃ j, Mixed v ρ B d j a ∧ Active v ρ B h c a) := by
  classical
  by_cases pred : ∃ j, Mixed v ρ B d j a
  · obtain ⟨j,hj⟩ := pred
    exact Or.inr ⟨j,hj,mixed_active e⟩
  have ab : a ≠ b := fun he => no_mixed_self s o a (he.symm ▸ e)
  obtain ⟨ha,hb,x,t,ht,path,req⟩ := e
  obtain ⟨y,_,eq⟩ := named_pair hb req.1
  have hbad : ¬Good v ρ B h c a :=
    fun good => pred (good_predecessor s.flip o nn no ha good)
  refine Or.inl ⟨t,x,y,ha,hb,ab,ht,eq,path,req,?_,?_,?_,cont⟩
  · exact lt_of_not_ge (fun he => hbad (Or.inr ⟨b,x,t,hb,ht,path,req,Or.inl he⟩))
  · exact lt_of_not_ge (fun he => hbad (Or.inr ⟨b,x,t,hb,ht,path,req,Or.inr he⟩))
  · intro r z u hr w hreq
    exact pred ⟨r,hr,ha,u,z,walk_away w hr.1,w,hreq⟩

/-- With one genuine initial continuation, at most six steps are needed:
either an actual priced stop, or the same live paired triangle in both
colours. This is still conditional on eliminating that live triangle. -/
theorem alternating (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ u : OwnerMap I G, IsEFX v u)
    (hc : C.card = 9) {a b : I} (e₁ : Mixed v ρ B c b a) (cont : Active v ρ B h d a) :
    (∃ a' b' t x y, Stop v ρ B h c d x y a' b' t) ∨
    (∃ a' b' t x y, Stop v ρ B h d c x y a' b' t) ∨
    (∃ a' b' c', ∀ k : Bool, Mixed v ρ B (if k then d else c) b' a' ∧
      Mixed v ρ B (if k then d else c) c' b' ∧ Mixed v ρ B (if k then d else c) a' c') := by
  rcases step s o nn no e₁ cont with ⟨t,x,y,q⟩ | ⟨i₂,e₂,c₂⟩
  · exact Or.inl ⟨b,a,t,x,y,q⟩
  rcases step s.flip o nn no e₂ c₂ with ⟨t,x,y,q⟩ | ⟨i₃,e₃,c₃⟩
  · exact Or.inr (Or.inl ⟨i₂,b,t,x,y,q⟩)
  rcases step s o nn no e₃ c₃ with ⟨t,x,y,q⟩ | ⟨i₄,e₄,c₄⟩
  · exact Or.inl ⟨i₃,i₂,t,x,y,q⟩
  rcases step s.flip o nn no e₄ c₄ with ⟨t,x,y,q⟩ | ⟨i₅,e₅,c₅⟩
  · exact Or.inr (Or.inl ⟨i₄,i₃,t,x,y,q⟩)
  rcases step s o nn no e₅ c₅ with ⟨t,x,y,q⟩ | ⟨i₆,e₆,_⟩
  · exact Or.inl ⟨i₅,i₄,t,x,y,q⟩
  · exact Or.inr (Or.inr ⟨a,b,i₂,(six_steps (two_colour s o hc) e₁ e₂ e₃ e₄ e₅ e₆).2.2.2.2⟩)

/-- The real reserved deck starts the alternating process: nonexistence
forces a strict h-plus-pad request, not a vacant symbolic initial edge.
The two actual free labels may be interchanged in this conclusion. -/
theorem launch (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ u : OwnerMap I G, IsEFX v u)
    (hc : C.card = 9) :
    ∃ e f, Deck v C h ρ B e f ∧
      ((∃ a b t x y, Stop v ρ B h e f x y a b t) ∨
      (∃ a b t x y, Stop v ρ B h f e x y a b t) ∨
      (∃ a b j, ∀ k : Bool, Mixed v ρ B (if k then f else e) b a ∧
        Mixed v ρ B (if k then f else e) j b ∧ Mixed v ρ B (if k then f else e) a j)) := by
  obtain ⟨a,t,an,tn,ha,src,path,gain⟩ := o.initial s nn no
  have srca : PairSource v ρ B a := ⟨an,src,ha⟩
  rcases gain with gain | gain
  · have good : Good v ρ B h c a := Or.inl ⟨t,tn,path,gain⟩
    obtain ⟨b,edge⟩ := good_predecessor s.flip o nn no srca good
    exact ⟨d,c,s.flip,alternating s.flip o nn no hc edge (Or.inl ⟨t,tn,path,gain⟩)⟩
  · have good : Good v ρ B h d a := Or.inl ⟨t,tn,path,gain⟩
    obtain ⟨b,edge⟩ := good_predecessor s o nn no srca good
    exact ⟨c,d,s,alternating s o nn no hc edge (Or.inl ⟨t,tn,path,gain⟩)⟩

#print axioms launch
#print axioms alternating
#print axioms good_request
#print axioms good_predecessor
end EFXNPlusFive.Homogeneous.ProtectedStop
