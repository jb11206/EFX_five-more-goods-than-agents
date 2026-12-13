import EFXNPlusFive.CommonPlainNamed
import EFXNPlusFive.CommonSwapChoice

/-! The remaining G-pair payments on a true exterior triple [1495].
A fresh exterior singleton cannot be used to buy g+f, since it could
buy h+f along the same path with a literal two-centre return. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_six (parts : Parts C D {c,e,f} (O m)) (three : ({c,e,f} : Finset G).card = 3)
    (zc : z ∉ C) : Six h u z c e f := by
  have clean (y : G) (hy : y ∈ ({c,e,f} : Finset G)) : y ≠ h ∧ y ≠ u ∧ y ≠ z := by
    have n := parts.th _ hy
    rw [s.topPair,mem_insert,mem_singleton,not_or] at n
    exact ⟨n.1,n.2,fun eq => zc (eq ▸ parts.core_middle hy)⟩
  obtain ⟨ch,cu,cz⟩ := clean c (by simp)
  obtain ⟨eh,eu,ez⟩ := clean e (by simp)
  obtain ⟨fh,fu,fz⟩ := clean f (by simp)
  have hz : h ≠ z := fun eq => zc (eq ▸ s.highest.label)
  have uz : u ≠ z := fun eq => zc (eq ▸ (s.paid.active m (by simp)).2 s.at_u)
  have cf : c ∉ ({e,f} : Finset G) := by
    intro yes
    rw [insert_eq_of_mem yes] at three
    have lim := card_insert_le e ({f} : Finset G)
    rw [three,card_singleton] at lim
    omega
  have ef : e ≠ f := by
    intro eq
    rw [card_insert_of_notMem cf,eq,insert_eq_of_mem (mem_singleton_self f),card_singleton] at three
    contradiction
  exact ⟨by simp [s.hu,hz,ch.symm,eh.symm,fh.symm],by simp [uz,cu.symm,eu.symm,fu.symm],
    by simp [cz.symm,ez.symm,fz.symm],cf,ef⟩

theorem plain_g_request (hm : Home v O t m) (cp : c ∈ O p)
    (gate : Wants v O t {c,u}) (zc : z ∉ C)
    (quiet : ∀ j, j ≠ p → v j z ≤ value v j (O j)) (big : v m h ≤ v m z)
    (d : PlainPair v C O p t m (fun A => A p = {z}) P Q A σ)
    (pose : Pose v O p t m D (O m) B τ) (rise : Rise v A B) (bare : B p = {z})
    (parts : Parts C D {c,e,f} (O m)) (three : ({c,e,f} : Finset G).card = 3)
    (dc : 2 ≤ D.card) (pay : Early.Guarded v B D)
    (low : ∀ j, j = p ∨ Home v O t j → value v j D < v j h)
    (ft : f ∈ O t) (xj : InX v O p t j)
    (want : value v j (B j) < value v j {g,f}) : False := by
  have base := s.inside_setup hm
  have stage : Stage D {h,u,z,c,e,f} p m t B := by
    have eq : insert z (({c,e,f} : Finset G) ∪ O m) = ({h,u,z,c,e,f} : Finset G) := by
      ext y;rw [s.topPair];simp only [mem_insert,mem_union,mem_singleton];tauto
    rw [← eq]
    exact s.desk_stage hm pose parts dc bare
  have cone := s.desk_cone hm pose dc
  obtain ⟨r,δ,xr,src,path⟩ := cone.source xj
  by_cases active : τ r = p
  · have walk : Walk (XArrow v O B p t) r j := by
      by_cases jr : j = r
      · rw [jr]
      exact (path.along j (by rw [path.endslot];exact Ne.symm jr)).1
    have way : Walk (Away v O t B) r j :=
      Relation.ReflTransGen.mono (fun _ _ ed => ⟨ed.1.2,ed.2.1.2,ed.2.2⟩) _ _ walk
    rw [pair_comm g f] at want
    obtain ⟨W,act⟩ := give pose.clear way xj.2 want
    obtain ⟨ρ,mount⟩ := pose.shift_left active act
    have keep := hold_private s.paid quiet pose parts dc bare active act
    have fg : f ≠ g := fun eq => s.spare.free t (eq ▸ ft)
    have pout : ¬ Home v O t p := fun path => (distinct s.paid).1 (s.psource.no_entry path).symm
    have see := mono_value s.trial.nn p (show O p ⊆ O p ∪ (O t).erase f from subset_union_left)
    obtain ⟨l,gain⟩ := act.improved
    exact d.opt _ _ W ρ mount (s.plain_g_parts ft) (card_pair fg) ⟨p,pout,see⟩ keep
      ⟨rise.trans act.better.rise,l,(rise l).trans_lt gain⟩
  have nm : τ r ≠ m := fun e' => pose.frozen.out xr.2 (e'.symm ▸ hm)
  obtain ⟨q,_,qr⟩ := pose.aside_mem s.paid xr.2 active nm
  have six := s.plain_six parts three zc
  have nn := s.trial.nn
  have uC := (s.paid.active m (by simp)).2 s.at_u
  have cC := (s.paid.active p (by simp)).2 cp
  have eC := parts.core_middle (by simp : e ∈ ({c,e,f} : Finset G))
  have fC := (s.paid.active t (by simp)).2 ft
  have floor (i : I) (hi : Other p m i) : value v i (O i) ≤ desk v O B p i := by
    simpa only [desk,ite_eq_right hi.1] using pose.rise i
  have bills (i : I) (hi : Other p m i) :
      Pays v (fun r => v r h) D i (desk v O B p i) :=
    ⟨(base.cap i).trans (floor i hi),by simp only [desk,ite_eq_right hi.1];exact pay i⟩
  obtain ⟨k,tk,bid⟩ := gate
  have inc : desk v O B p k < value v k {c,u} := by rw [cone.oldPrice k tk]; exact bid
  have aim := inc.trans_le (major_pair nn s.hu (s.highest.best k c cC))
  obtain ⟨ρ,travel,fixed⟩ := cone.mixed_path stage tk aim
  have mix := (two_mounts stage travel six bills (fun i => s.highest.best i u uC)
    (fun i => s.highest.best i c cC) inc.le).2
  have route := delivery_of_path (Q := switched B ρ t {c,u}) cone path xj
    (fun _ xi => unchanged xi fixed) want
  have qs := cone.bare_price xr qr src
  have real : switched B ρ t {c,u} r = {q} := (unchanged xr fixed).trans qr
  have hf : h ≠ f := fun eq => six.hfree (by rw [eq];simp)
  have high : v p h ≤ v p z := by
    simpa only [bare,value,sum_singleton] using (base.cap p).trans (pose.rise p)
  exact s.trial.no (bare_return nn mix.rack (cone.away xr).1 real six.skip.1 six.skip.2
    (fun i => s.highest.best i e eC) (fun i => s.highest.best i f fC)
    (s.highest.best j g s.spare.mem) hf
    (fun i hi => (qs i hi).trans (mix.gain i hi))
    (fun i hi => ((quiet i hi.1).trans (floor i hi)).trans (mix.gain i hi))
    (heads_of_ge nn (low p (.inl rfl)).le) high
    ⟨big,heads_of_ge nn ((low m (.inr hm)).le.trans big)⟩ route)

end TwoLow
end EFXNPlusFive.CommonTopMenu
