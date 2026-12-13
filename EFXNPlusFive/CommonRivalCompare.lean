import EFXNPlusFive.CommonRivalStock

/-! Grow the live ticket by one atom, or shift it to a funded high
pair and let the comparison centre receive the whole new ticket. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W V : I → Finset G} {C P T M J K U D N : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d l : I} {σ τ ρ : Equiv.Perm I}


namespace ThreeRack
variable (R : ThreeRack v h D p t m U V)
include R

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem flip_pt : ThreeRack v h D t p m U V :=
  ⟨R.vacant.2,⟨R.vacant.1.symm,R.sep⟩,
    fun g ng => by
      obtain ⟨i,oi,it,gi⟩ := R.cover g ng
      exact ⟨i,⟨it,oi.2⟩,oi.1,gi⟩,
    fun i oi ip => R.free i ⟨ip,oi.2⟩ oi.1,
    fun i j oi oj ip jp => R.uniq i j ⟨ip,oi.2⟩ ⟨jp,oj.2⟩ oi.1 oj.1,
    fun i oi ip => R.shape i ⟨ip,oi.2⟩ oi.1,
    fun i oi ip => R.paid i ⟨ip,oi.2⟩ oi.1⟩

omit [Fintype I] [Fintype G] in
theorem grow (nn : ∀ i g, 0 ≤ v i g) (hr : OffThree p t m r)
    (slot : V r = D) (dn : D.Nonempty)
    (eq : U = insert y J) (fresh : y ∉ J)
    (out : ∀ i, OffThree p t m i → Heads v i (insert y D) (value v i (V i))) :
    ThreeRack v h (insert y D) p t m J (swapIn V r (insert y D)) := by
  have W := (Wake.owner R).pad hr (show y ∈ U by rw [eq];simp) eq fresh
  rw [slot] at W
  refine ⟨W.sep,W.vacant,W.cover,W.free,W.uniq,?_,?_⟩
  · intro i oi it
    by_cases ir : i=r
    · exact .inl (by rw [ir,swapIn_self])
    rw [swapIn_off _ ir]
    refine .inr ((R.shape i oi it).resolve_left ?_)
    intro eq'
    obtain ⟨d,hd⟩ := dn
    exact ir (R.uniq i r oi hr.1 it hr.2 d (by rwa [eq']) (by rwa [slot]))
  intro i oi it
  have gain : value v i (V i) ≤ value v i (swapIn V r (insert y D) i) := by
    by_cases ir : i=r
    · rw [ir,swapIn_self,slot]
      exact mono_value nn _ (subset_insert _ _)
    rw [swapIn_off _ ir]
  exact Pays.mono ⟨(R.paid i oi it).1,out i ⟨oi,it⟩⟩ gain

theorem compare (nn : ∀ i g, 0 ≤ v i g) (hr : OffThree p t m r)
    (slot : V r = D) (dn : D.Nonempty)
    (parts : Parts U P M {h,z,y}) (hy : h ≠ y) (zy : z ≠ y)
    (bound : ∀ i, v i z ≤ v i h)
    (rp : Regular v (fun i => v i h) D P)
    (rm : Regular v (fun i => v i h) D M)
    (pp : Pays v (fun i => v i h) (insert y D) p (value v p P))
    (mm : Pays v (fun i => v i h) (insert y D) m (value v m M))
    (out : ∀ i, OffThree p t m i → Heads v i (insert y D) (value v i (V i)))
    (σ : Equiv.Perm I) (fp : σ p = p) (fm : σ m = m) (ft : σ t = t)
    (gain : ∀ i, OffThree p t m i → value v i (V i) ≤ value v i (switched V σ r {h,z} i)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  have dis (d : G) (hd : d ∈ D) := R.free r hr.1 hr.2 d (by rwa [slot])
  have yu : y ∈ U := (parts.cover _).mpr (.inr (.inr (by simp)))
  have yd : y ∉ D := fun hd => dis _ hd yu
  have take (i : I) (c : ℝ) (pay : Pays v (fun i => v i h) (insert y D) i c) :
      Pays v (fun i => v i h) D i c := by
    have whole := pay.2 y (mem_insert_self _ _)
    rw [erase_insert yd] at whole
    exact ⟨pay.1,fun x hx => (self_heads nn i _ x hx).trans whole⟩
  have zh : ({h,z} : Finset G) ⊆ {h,z,y} := by simp
  have regular : Regular v (fun i => v i h) D {h,z} :=
    .inr (.inr ⟨_,_,rfl,fun _ => le_rfl,bound⟩)
  have high := atom_le nn t (show h ∈ ({h,z} : Finset G) by simp)
  have hzOld (i : I) (c : ℝ) (hc : v i h ≤ c) : Heads v i {h,z} c :=
    pair_heads nn hc ((bound i).trans hc)
  rcases le_total (value v t (insert y D)) (value v t {h,z}) with le|le
  · let F := P ∪ M ∪ {h,z}
    have eq : U = insert y F := by
      ext x;rw [parts.cover];simp only [F,mem_union,mem_insert,mem_singleton];tauto
    have free : y ∉ F := by
      have yp : y ∉ P := fun e => parts.ph _ e (by simp)
      have ym : y ∉ M := fun e => parts.th _ e (by simp)
      simp [F,yp,ym,hy.symm,zy.symm]
    have full := R.grow nn hr slot dn eq free out
    have pt : Parts F P M {h,z} := by
      refine ⟨?_,parts.pt,fun x xp h' => parts.ph x xp (zh h'),fun x xm h' => parts.th x xm (zh h')⟩
      intro x;simp only [F,mem_union,or_assoc]
    have tp : Pays v (fun i => v i h) (insert y D) t (value v t {h,z}) :=
      ⟨high,fun x hx => (self_heads nn t _ x hx).trans le⟩
    apply full.finish nn P M {h,z} pt pp mm tp
      ⟨Wake.normal nn rm (take _ _ pp),hzOld p _ pp.1⟩
      ⟨Wake.normal nn rp (take _ _ mm),hzOld m _ mm.1⟩
      ⟨Wake.normal nn rp (take _ _ tp),Wake.normal nn rm (take _ _ tp)⟩
    intro i oi it
    have cap := take _ _ (full.paid i oi it)
    exact ⟨Wake.normal nn rp cap,Wake.normal nn rm cap,hzOld i _ cap.1⟩
  let F := P ∪ M ∪ insert y D
  have pt : Parts F P M (insert y D) := by
    refine ⟨?_,parts.pt,?_,?_⟩
    · intro x;simp only [F,mem_union,or_assoc]
    · intro x xp hx
      rcases mem_insert.mp hx with rfl|xd
      · exact parts.ph _ xp (by simp)
      exact dis _ xd ((parts.cover x).mpr (.inl xp))
    intro x xm hx
    rcases mem_insert.mp hx with rfl|xd
    · exact parts.th _ xm (by simp)
    exact dis _ xd ((parts.cover x).mpr (.inr (.inl xm)))
  have split (x) : (x ∈ U ∨ x ∈ V r) ↔ (x ∈ F ∨ x ∈ ({h,z} : Finset G)) := by
    rw [parts.cover,slot];simp only [F,mem_insert,mem_union,mem_singleton];tauto
  have fresh (x) (xh : x ∈ ({h,z} : Finset G)) : x ∉ F := by
    intro xf
    rcases (pt.cover _).mp xf with xp|xm|xd
    · exact parts.ph _ xp (zh xh)
    · exact parts.th _ xm (zh xh)
    rcases mem_insert.mp xd with rfl|xd
    · simp [hy.symm,zy.symm] at xh
    exact dis _ xd ((parts.cover x).mpr (.inr (.inr (zh xh))))
  have full := R.switch hr σ fp fm ft _ _ split fresh regular gain
  have tp : Pays v (fun i => v i h) D t (value v t (insert y D)) :=
    take _ _ ⟨high.trans le,self_heads nn _ _⟩
  apply full.finish nn P M (insert y D) pt (take _ _ pp) (take _ _ mm) tp
    ⟨Wake.normal nn rm (take _ _ pp),pp.2⟩ ⟨Wake.normal nn rp (take _ _ mm),mm.2⟩
    ⟨Wake.normal nn rp tp,Wake.normal nn rm tp⟩
  intro i oi it
  have cap := full.paid i oi it
  exact ⟨Wake.normal nn rp cap,Wake.normal nn rm cap,
    fun x hx => (out i ⟨oi,it⟩ x hx).trans (gain i ⟨oi,it⟩)⟩

end ThreeRack
#print axioms ThreeRack.compare
end
end EFXNPlusFive.CommonTopMenu

