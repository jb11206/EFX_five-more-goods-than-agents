import EFXNPlusFive.ProtectedTwo
import EFXNPlusFive.ProtectedPivot
import EFXNPlusFive.ProtectedHighBuyers
import EFXNPlusFive.OneLowComplete

/-!
# From actual cut inventory to two opposite optimal rounds or a live cycle

A low paired top at a real stop forces a mobile position. The one-low
exit and the cross witness are derived anew for each promoted maximum.
-/
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous
open Finset PaidFour Quartet ProtectedStop
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P D : Finset I} {B : I → Finset G}
  {h c d x y : G} {ρ i j r t : I} {p : I → ℕ}


variable {a b u : I} {q : G} {R T : Finset G}


variable {l m n f g : G} {w : I}


variable {M : Finset I} {A U : I → Finset G} {e k : G} {p' : I → ℕ}


def LiveCycle (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I) : Prop :=
  ∃ (B : I → Finset G) (c d : G) (p : I → ℕ) (a b j : I),
    Deck v C h ρ B c d ∧ Optimal v C h ρ B p ∧ Priority v C h p ∧ Cycle v ρ B c d a b j

theorem Prefix.stopped (s : Prefix v C h ρ M B c d p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (hc : C.card = 9) (nc : ¬LiveCycle v C h ρ) :
    ∃ e k a b t x y, Prefix v C h ρ M B e k p ∧ Stop v ρ B h e k x y a b t := by
  obtain ⟨e,k,d',cases⟩ := launch s.deck s.opt nn no hc
  rcases cases with ⟨a,b,t,x,y,z⟩ | ⟨a,b,t,x,y,z⟩ | ⟨a,b,j,cy⟩
  · exact ⟨e,k,a,b,t,x,y,{ s with deck := d' },z⟩
  · exact ⟨k,e,a,b,t,x,y,{ s with deck := d'.flip },z⟩
  · exact (nc ⟨B,e,k,p,b,a,j,d',s.opt,s.order,
      fun i => ⟨(cy i).1,(cy i).2.2,(cy i).2.1⟩⟩).elim

theorem ProtectedStop.Stop.low (z : Stop v ρ B h c d x y a b t)
    (s : Deck v C h ρ B c d) : ¬Top v C b h := by
  have xc := (s.pair_info z.last.1 z.packet z.xy).1
  exact fun hi => z.badHolder.not_ge (hi.2 _ xc)

theorem ProtectedStop.Stop.protected (z : Stop v ρ B h c d x y a b t)
    (s : Prefix v C h ρ M B c d p)
    (cut : Cut v C D h) (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (hc : C.card = 9) (gen : ∀ i, Function.Injective (value v i)) :
    Protected v C D h ρ (chargedRows C B) B := by
  have r := s.deck.reserve hc
  rcases r.low_or_protected cut with few | ep
  · exfalso
    apply no
    apply OneLow.one_low_stop_exit s.deck s.opt s.order hc nn (gen b) z
    intro j _ jb pair
    by_contra low
    exact jb (card_le_one.mp few j ((mem_lowRows _).mpr ⟨r.paired pair,low⟩)
      b ((mem_lowRows _).mpr ⟨r.paired z.last.2.2,z.low s.deck⟩))
  · exact ep

theorem rounds_of_deck (s : Deck v C h ρ B c d)
    (cut : Cut v C D h) (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (hc : C.card = 9) (gen : ∀ i, Function.Injective (value v i))
    (nc : ¬LiveCycle v C h ρ) :
    ∃ M U, M.Nonempty ∧ Rounds v C D h ρ M U := by
  obtain ⟨M,U,mob⟩ := mobile_exists s gen
  refine ⟨M,U,?_,?_⟩
  · obtain ⟨_,_,_,s₀⟩ := mob.initial
    obtain ⟨_,_,_,b,_,_,_,s',z⟩ := s₀.stopped nn no hc nc
    exact ⟨b,s'.mobile (z.low s'.deck) z.last.2.2⟩
  intro i im
  obtain ⟨B,c,d,p,f⟩ := mob.choose i im
  obtain ⟨e,k,a,b,t,x,y,s',z⟩ := f.toPrefix.stopped nn no hc nc
  have ep := z.protected s' cut nn no hc gen
  have first : First v C h ρ M U i B e k p := ⟨s',f.mem,f.fixed,f.front,f.pair⟩
  obtain ⟨rfl,round⟩ := round_of_first first ep z nn no
    (Pivot.witness z ep s'.deck s'.opt s'.order hc nn no)
  exact ⟨a,t,B,e,k,x,y,p,round⟩

theorem opposite_rounds (s : Deck v C h ρ B c d)
    (cut : Cut v C D h) (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A)
    (hc : C.card = 9) (gen : ∀ i, Function.Injective (value v i))
    (nc : ¬LiveCycle v C h ρ) :
    ∃ M U a b t u B c d x y p A e k f g p',
      Rounds v C D h ρ M U ∧ M = {a,b} ∧
        Round v C D h ρ M U b a t B c d x y p ∧
        Round v C D h ρ M U a b u A e k f g p' := by
  obtain ⟨M,U,⟨b,bm⟩,all⟩ := rounds_of_deck s cut nn no hc gen nc
  obtain ⟨a,t,B,c,d,x,y,p,r⟩ := all b bm
  obtain ⟨j,u,A,e,k,f,g,p',r'⟩ := all a r.am
  have eq := r.exactly_two nn no gen all
  have jm := r'.am
  rw [eq,mem_insert,mem_singleton] at jm
  have jb := jm.resolve_left r'.ab
  subst j
  exact ⟨M,U,a,b,t,u,B,c,d,x,y,p,A,e,k,f,g,p',all,eq,r,r'⟩

end
#print axioms ProtectedStop.Stop.protected
#print axioms rounds_of_deck
#print axioms opposite_rounds
end EFXNPlusFive.Homogeneous
