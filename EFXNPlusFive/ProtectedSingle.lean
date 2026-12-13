import EFXNPlusFive.ProtectedUniqueLow
import EFXNPlusFive.ProtectedHighCone

/-! Every genuine mixed request has its exclusive paired origin.
This lets the paid cross banks constrain both colours of actual offers,
not merely the selected examples along each triangle edge. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet CommonTopRepair

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {ρ a b j : I} {B : I → Finset G}
variable {h c d : G} {p : I → ℕ}

theorem req_from_predecessor (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (tri : Cycle v ρ B c d a b j) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    {t : I} {z : G} (tn : t ≠ ρ) (req : Request v B c z a t) : Walk (Edge v ρ B) j t := by
  obtain ⟨r,rn,src,path⟩ := ordinary_origin (o.clear s) tn
  have ha := (tri false).1.1
  obtain ⟨_,_,bare⟩ := actual_high_bare s o pr nn no hc tri ab aj bj ha tn req
  have rs : PairSource v ρ B r := by
    rcases s.form r rn with ⟨g,gn,eq⟩ | hh
    · exact (bare r g rn src eq gn path).elim
    · exact ⟨rn,src,hh.1⟩
  let E (k : Bool) := Mixed v ρ B (if k then d else c)
  have toA (k : Bool) : E k j a ∧ E k b j ∧ E k a b :=
    ⟨(tri k).2.2,(tri k).2.1,(tri k).1⟩
  have h := only_origin (two_colour s o hc) toA false
    (show E false r a from ⟨rs,ha,z,t,tn,path,req⟩)
  exact h ▸ path

/-- The complete single-pivot data at a live cycle with some low root.
The two unpaid crosses use the other slots' actual pivots. The
reciprocals are genuinely paid by every ordinary observer. -/
structure LowTriangleBank (v : I → G → ℝ) (C : Finset G) (ρ : I) (B : I → Finset G)
    (h c d : G) (a b j : I) (u z x y v' q : G) : Prop where
  pa : B a = {u,z}
  pb : B b = {x,y}
  pj : B j = {v',q}
  low : ¬ Top v C a h
  firstTop : Top v C a u
  highB : Top v C b h
  highJ : Top v C j h
  soleA : ∀ i w, i ≠ ρ → (Request v B c w a i ∨ Request v B d w a i) → w = u
  soleB : ∀ i w, i ≠ ρ → (Request v B c w b i ∨ Request v B d w b i) → w = x
  soleJ : ∀ i w, i ≠ ρ → (Request v B c w j i ∨ Request v B d w j i) → w = v'
  forwardNeed : ∃ i, i ≠ ρ ∧ value v i (B i) < value v i {x,z}
  backwardNeed : ∃ i, i ≠ ρ ∧ value v i (B i) < value v i {v',z}
  safeB : ∀ i, i ≠ ρ → value v i {u,y} ≤ value v i (B i)
  safeJ : ∀ i, i ≠ ρ → value v i {u,q} ≤ value v i (B i)

set_option maxHeartbeats 1500000 in
theorem low_triangle_bank (s : Deck v C h ρ B c d)
    (o : Optimal v C h ρ B p) (pr : Priority v C h p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (gen : ∀ i, Function.Injective (value v i))
    (tri : Cycle v ρ B c d a b j) (ab : a ≠ b) (aj : a ≠ j) (bj : b ≠ j)
    (low : ¬Top v C a h) :
    ∃ u z x y v' q, LowTriangleBank v C ρ B h c d a b j u z x y v' q := by
  classical
  have highB := (consecutive_not_low s o pr nn no hc gen tri ab aj bj).resolve_left low
  have highJ := (consecutive_not_low s o pr nn no hc gen tri.rotate.rotate
    aj.symm bj.symm ab).resolve_right low
  obtain ⟨ha,hb,x,tA,an,pa,reqA⟩ : Mixed v ρ B c a b := (tri false).1
  obtain ⟨_,hj,v',tB,bn,pb,reqB⟩ : Mixed v ρ B c b j := (tri false).2.1
  obtain ⟨_,_,u,tJ,jn,pj,reqJ⟩ : Mixed v ρ B c j a := (tri false).2.2
  obtain ⟨_,_,u',tD,dn,pd,reqD⟩ : Mixed v ρ B d j a := (tri true).2.2
  obtain ⟨top,z,uz,aB,hguard⟩ :=
    low_root_bank s.flip o pr nn no hc tri.flip ab aj bj low jn pj reqJ
  have top' := low_root_offer_top s o pr nn no hc tri ab aj bj low dn pd reqD
  have tops_eq (q r : G) (hq : Top v C a q) (hr : Top v C a r) : q = r := by
    have he := le_antisymm (hr.2 _ hq.1) (hq.2 _ hr.1)
    exact singleton_inj.mp (gen a (by simpa only [v_one] using he))
  have ue : u' = u := tops_eq _ _ top' top
  subst u'
  obtain ⟨y,xy,bB⟩ := named_pair hb reqA.1
  obtain ⟨q,vq,jB⟩ := named_pair hj reqB.1
  have guardB : Heads v a {x,y,z} (v a u) := by
    have he : insert z (B b) = ({x,y,z} : Finset G) := by
      rw [bB]; ext g; simp only [mem_insert,mem_singleton]; tauto
    intro g hg
    have h' := (hguard b (Or.inl rfl) g (he.symm ▸ hg)).le
    rwa [he] at h'
  have guardJ : Heads v a {v',q,z} (v a u) := by
    have he : insert z (B j) = ({v',q,z} : Finset G) := by
      rw [jB]; ext g; simp only [mem_insert,mem_singleton]; tauto
    intro g hg
    have h' := (hguard j (Or.inr rfl) g (he.symm ▸ hg)).le
    rwa [he] at h'
  obtain ⟨⟨k,kn,kneed⟩,⟨l,ln,lneed⟩⟩ := cross_need s o pr nn no hc tri ab aj bj
    aB bB jB uz xy vq top an bn jn dn pa pb pj pd reqA reqB reqJ reqD guardB guardJ
  have soleA (i : I) (g : G) (inr : i ≠ ρ) (r : Request v B c g a i ∨ Request v B d g a i) :
      g = u := by
    rcases r with r | r
    · have jTo := req_from_predecessor s o pr nn no hc tri ab aj bj inr r
      exact tops_eq _ _ (low_root_offer_top s.flip o pr nn no hc tri.flip ab aj bj low inr jTo r) top
    · have jTo := req_from_predecessor s.flip o pr nn no hc tri.flip ab aj bj inr r
      exact tops_eq _ _ (low_root_offer_top s o pr nn no hc tri ab aj bj low inr jTo r) top
  have soleB (i : I) (g : G) (inr : i ≠ ρ) (r : Request v B c g b i ∨ Request v B d g b i) :
      g = x := by
    by_contra notX
    rcases r with r | r
    · have ge : g = y := by
        have hw := r.1
        rw [bB,mem_insert,mem_singleton] at hw
        exact hw.resolve_left notX
      subst g
      have path := req_from_predecessor s o pr nn no hc tri.rotate bj ab.symm aj.symm inr r
      exact (not_lt_of_ge (forward_mate_paid s o pr nn no hc tri ab aj bj
        aB bB uz xy inr jn path pj r reqJ k kn)) kneed
    · have ge : g = y := by
        have hw := r.1
        rw [bB,mem_insert,mem_singleton] at hw
        exact hw.resolve_left notX
      subst g
      have path := req_from_predecessor s.flip o pr nn no hc tri.flip.rotate bj ab.symm aj.symm inr r
      exact (not_lt_of_ge (forward_mate_paid s.flip o pr nn no hc tri.flip ab aj bj
        aB bB uz xy inr dn path pd r reqD k kn)) kneed
  have soleJ (i : I) (g : G) (inr : i ≠ ρ) (r : Request v B c g j i ∨ Request v B d g j i) :
      g = v' := by
    by_contra notV
    rcases r with r | r
    · have ge : g = q := by
        have hw := r.1
        rw [jB,mem_insert,mem_singleton] at hw
        exact hw.resolve_left notV
      subst g
      have path := req_from_predecessor s o pr nn no hc tri.rotate.rotate aj.symm bj.symm ab inr r
      exact (not_lt_of_ge (backward_mate_paid s o pr nn no hc tri ab aj bj
        aB jB uz vq inr jn path pj r reqJ l ln)) lneed
    · have ge : g = q := by
        have hw := r.1
        rw [jB,mem_insert,mem_singleton] at hw
        exact hw.resolve_left notV
      subst g
      have path := req_from_predecessor s.flip o pr nn no hc tri.flip.rotate.rotate aj.symm bj.symm ab inr r
      exact (not_lt_of_ge (backward_mate_paid s.flip o pr nn no hc tri.flip ab aj bj
        aB jB uz vq inr dn path pd r reqD l ln)) lneed
  obtain ⟨_,_,vD,tE,en,pe,reqE⟩ : Mixed v ρ B d b j := (tri true).2.1
  have eqVD : vD = v' := soleJ _ _ en (Or.inr reqE)
  subst vD
  obtain ⟨_,_,xD,tF,fn,pf,reqF⟩ : Mixed v ρ B d a b := (tri true).1
  have eqXD : xD = x := soleB _ _ fn (Or.inr reqF)
  subst xD
  have safeB (i : I) (inr : i ≠ ρ) : value v i {u,y} ≤ value v i (B i) := by
    by_contra! bad
    exact reciprocal_not_both s o pr nn no hc tri ab aj bj aB bB jB uz xy vq
      an en jn pa pe pj reqA reqE reqJ inr kn bad (by simpa [pair_comm] using kneed)
  have safeJ (i : I) (inr : i ≠ ρ) : value v i {u,q} ≤ value v i (B i) := by
    by_contra! bad
    exact reciprocal_not_both s o pr nn no hc tri.rotate.rotate aj.symm bj.symm ab
      jB aB bB vq uz xy jn fn bn pj pf pb reqJ reqF reqB ln inr
      (by simpa [pair_comm] using lneed) bad
  exact ⟨u,z,x,y,v',q,aB,bB,jB,low,top,highB,highJ,soleA,soleB,soleJ,
    ⟨k,kn,by simpa [pair_comm] using kneed⟩,⟨l,ln,by simpa [pair_comm] using lneed⟩,safeB,safeJ⟩

#print axioms low_triangle_bank
end EFXNPlusFive.Homogeneous.ProtectedStop
