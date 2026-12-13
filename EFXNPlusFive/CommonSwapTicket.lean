import EFXNPlusFive.CommonSwapPaths

/-!
# Replace the released three-label ticket, not an old price record

After the high path the original B is entirely in reserve. It cannot
also be present at any slot. We may therefore designate the new triple
as the exceptional non-atomic receipt, checking all its heads now.
The old bare path then yields exactly three unused labels: q,e,z.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

theorem change_ticket (rack : Rack v (fun i => v i h) D p m P A)
    (missing : ∀ i, Other p m i → A i ≠ D)
    (guard : ∀ i, Other p m i → Heads v i J (value v i (A i))) :
    Rack v (fun i => v i h) J p m P A :=
  ⟨rack.sep,rack.cover,rack.free,rack.uniq,
    fun i hi => .inr ((rack.shape i hi).resolve_left (missing i hi)),
    fun i hi => ⟨(rack.paid i hi).1,guard i hi⟩⟩

namespace SwapPost
variable (s : SwapPost v C rank O p t m h u g a b x y w z B ρ V)
include s

theorem inB (he : e ∈ ({b,g,x} : Finset G)) : e ∈ C :=
  s.parts.swap.core_middle he

theorem offB (he : e ∈ ({b,g,x} : Finset G)) : e ∉ insert w (insert z ({h,y} : Finset G)) :=
  s.rack.free _ (s.toSwapTable.cone.away s.holder).1 _ (by rwa [s.active])

theorem unused (oj : Other p m j) (bare : V j = {q}) :
    q ∉ insert w (insert z ({b,g,x} : Finset G)) := by
  have xj : q ∈ V j := by rw [bare];simp
  intro mem
  rcases mem_insert.mp mem with eq|mem
  · exact s.rack.free _ oj _ xj (by rw [eq];simp)
  rcases mem_insert.mp mem with eq|mem
  · exact s.rack.free _ oj _ xj (by rw [eq];simp)
  have eq := s.rack.uniq j (ρ.symm p) oj (s.toSwapTable.cone.away s.holder).1 q xj
    (by rwa [s.active])
  have n := s.toSwapTable.size
  rw [←s.active,←eq,bare,card_singleton] at n;contradiction

theorem release (d : SwapPath v V p m (ρ.symm p) k σ {h,y}) :
    Rack v (fun i => v i h) {b,g,x} p m (insert w (insert z {b,g,x}))
      (switched V σ (ρ.symm p) {h,y}) := by
  refine s.rack.deliver d.src d.grant ?_ ?_
    (.inr (.inr ⟨h,y,rfl,fun _ => le_rfl,fun j => s.highest.best j _ s.toSwapTable.yc⟩))
  · intro c;rw [s.active];simp only [mem_insert,mem_singleton];tauto
  intro c hc mem
  rcases mem_insert.mp mem with eq|mem
  · exact s.toSwapTable.rev.six.skip.1 (mem_insert_of_mem (eq ▸ hc))
  rcases mem_insert.mp mem with eq|mem
  · exact s.toSwapTable.rev.six.skip.2 (eq ▸ hc)
  exact s.offB mem (mem_insert_of_mem (mem_insert_of_mem hc))

theorem replacement (d : SwapPath v V p m (ρ.symm p) k σ {h,y})
    (he : e ∈ ({b,g,x} : Finset G)) (oj : Other p m j) (bare : V j = {q})
    (keep : switched V σ (ρ.symm p) {h,y} j = {q})
    (bank : ∀ i, Other p m i →
      Heads v i (insert w (({b,g,x} : Finset G).erase e)) (value v i (V i)))
    (path : Delivery v (switched V σ (ρ.symm p) {h,y}) p m j i τ
      (insert w (({b,g,x} : Finset G).erase e))) :
    ∃ A, Rack v (fun i => v i h) (insert w (({b,g,x} : Finset G).erase e)) p m {q,e,z} A ∧
      ∀ l, Other p m l → value v l (V l) ≤ value v l (A l) := by
  let J := insert w (({b,g,x} : Finset G).erase e)
  let U := switched V σ (ρ.symm p) {h,y}
  have released := s.release d
  have missing (l : I) (lo : Other p m l) : U l ≠ {b,g,x} := by
    intro eq
    exact released.free _ lo e (show e ∈ U l by rwa [eq])
      (mem_insert_of_mem (mem_insert_of_mem he))
  have current := change_ticket released missing
    (fun i hi => Heads.raise (bank i hi) (d.grant.gain _ hi))
  have vacant := s.unused oj bare
  have ew : e ≠ w := fun eq => s.offB he (by rw [eq];simp)
  have zw := s.toSwapTable.zn s.toSwapTable.wc
  refine ⟨_,current.deliver (F' := {q,e,z}) oj path ?_ ?_ (.inl rfl),
    fun l lo => (d.grant.gain l lo).trans (path.gain l lo)⟩
  · intro c
    have back : c = e → c ∈ ({b,g,x} : Finset G) := fun eq => eq.symm ▸ he
    rw [keep]
    simp only [mem_insert,mem_singleton,mem_erase] at back ⊢
    tauto
  intro c hc hc'
  rcases mem_insert.mp hc' with eq | eq
  · rw [eq] at hc
    rcases mem_insert.mp hc with e'|e'
    · exact vacant (by rw [e'];simp)
    exact vacant (mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase e')))
  rcases mem_insert.mp eq with eq|eq
  · rw [eq] at hc
    simp [ew] at hc
  rw [mem_singleton.mp eq] at hc
  rcases mem_insert.mp hc with e'|e'
  · exact zw e'
  exact s.zc (s.inB (mem_of_mem_erase e'))

#print axioms replacement

end SwapPost
end EFXNPlusFive.CommonTopMenu
