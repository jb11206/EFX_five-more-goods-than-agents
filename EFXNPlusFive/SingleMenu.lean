import EFXNPlusFive.SingleOverloads
import EFXNPlusFive.ExchangeMarket
import EFXNPlusFive.HighStationary

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous.Single
open Finset Quartet ProtectedStop Exchange
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}

variable {D L : Finset I} {F H : I → ℝ}
  {U V A : I → Finset G} {S Z : Finset G} {σ : Equiv.Perm I}
  {α β : ℝ}

/-- i can cover both the S debt and the opposite mixed triple using B₀. -/
def Friendly (v : I → G → ℝ) (i : I) (c d u b x y f z : G) :=
  value v i {x,b,z} ≤ value v i {u,y} ∧ value v i {f,c,d} ≤ value v i {u,y}

def Permit (v : I → G → ℝ) (ρ i k : I) (B : I → Finset G) (c d u b x y f z : G) :=
  Via v ρ B k {x,b,z} ∧ ¬Bid v ρ B {u,y} ∧ ¬Friendly v i c d u b x y f z

theorem Permit.flip (p : Permit v ρ i k B c d u b x y f z) :
    Permit v ρ i k B d c u b x y f z := by
  refine ⟨p.1,p.2.1,?_⟩
  unfold Friendly
  rw [show ({f,d,c} : Finset G) = {f,c,d} by rw [pair_comm d c]]
  exact p.2.2

inductive Kind (v : I → G → ℝ) (ρ i k j : I) (B : I → Finset G)
    (c d u b x y f z : G) : Finset G → Finset G → Prop
  | PK : Kind v ρ i k j B c d u b x y f z {u,d} {f,c}
  | TP : Kind v ρ i k j B c d u b x y f z {x,y,b} {u,d}
  | TK : Kind v ρ i k j B c d u b x y f z {x,y,b} {f,c}
  | UP : Kind v ρ i k j B c d u b x y f z {x,y,z} {u,d}
  | TJ (via : Via v ρ B j {x,y,b}) : Kind v ρ i k j B c d u b x y f z {x,y,b} {u,z}
  | UL : Kind v ρ i k j B c d u b x y f z {x,y,z} {f,b}
  | SP : Kind v ρ i k j B c d u b x y f z {x,b,z} {u,d}
  | SK : Kind v ρ i k j B c d u b x y f z {x,b,z} {f,c}
  | SN (ok : Permit v ρ i k B c d u b x y f z) :
      Kind v ρ i k j B c d u b x y f z {x,b,z} {f,y}

def Menu (v : I → G → ℝ) (ρ i k j : I) (B : I → Finset G)
    (c d u b x y f z : G) (P Q : Finset G) :=
  (Kind v ρ i k j B c d u b x y f z P Q ∨ Kind v ρ i k j B d c u b x y f z P Q) ∨
  (Kind v ρ i k j B c d u b x y f z Q P ∨ Kind v ρ i k j B d c u b x y f z Q P)

theorem Menu.swap (mk : Menu v ρ i k j B c d u b x y f z P Q) :
    Menu v ρ i k j B c d u b x y f z Q P := Or.symm mk

theorem Menu.left (mk : Kind v ρ i k j B c d u b x y f z P Q) :
    Menu v ρ i k j B c d u b x y f z P Q := Or.inl (Or.inl mk)

theorem Menu.right (mk : Kind v ρ i k j B d c u b x y f z P Q) :
    Menu v ρ i k j B c d u b x y f z P Q := Or.inl (Or.inr mk)

theorem menu_flip (v : I → G → ℝ) (ρ i k j : I) (B : I → Finset G) (c d u b x y f z : G) :
    Menu v ρ i k j B d c u b x y f z = Menu v ρ i k j B c d u b x y f z := by
  funext P Q; apply propext
  exact ⟨fun t => Or.imp Or.symm Or.symm t,fun t => Or.imp Or.symm Or.symm t⟩

abbrev Contest (v : I → G → ℝ) (ρ i k j : I) (B : I → Finset G)
    (c d u b x y f z : G) (U : I → Finset G) :=
  Exchange.Market v (rows ρ i) (zone v ρ B k (rows ρ i)) B k j
    (Menu v ρ i k j B c d u b x y f z) U

theorem opposite (op : Contest v ρ i k j B c d u b x y f z U) :
    Contest v ρ i k j B d c u b x y f z U := by
  unfold Contest; rw [menu_flip]; exact op

abbrev AtTable (ρ i k j : I) (B U : I → Finset G) (P Q : Finset G) :=
  Shown (rows ρ i) (pairBook B k j P Q) U

abbrev Tested (v : I → G → ℝ) (ρ i : I) (U : I → Finset G) (T : Finset G) :=
  ∀ a ∈ rows ρ i, value v a T ≤ value v a (U a)


namespace Arena
variable (s : Arena v C ρ B h c d p i k j u b x y f z)
include s

theorem contest : ∃ U, Contest v ρ i k j B c d u b x y f z U :=
  market_exists (zone_sub _ _ _ _ _) s.kd s.jd s.kj (Menu.left Kind.PK).swap s.both

theorem standard (op : Contest v ρ i k j B c d u b x y f z U) :
    ∃ P Q, AtTable ρ i k j B U P Q ∧
      (Kind v ρ i k j B c d u b x y f z P Q ∨ Kind v ρ i k j B d c u b x y f z P Q) := by
  obtain ⟨P,Q,leg,shown⟩ := op.max.1.2
  rcases leg with pq|qp
  · exact ⟨P,Q,shown,pq⟩
  exact ⟨Q,P,swap_pair shown s.kd s.jd s.kj,qp⟩

theorem cycle (bl : Blocked v (rows ρ i) B k j P Q T) : Blocked v (rows ρ i) B k j Q T P :=
  perm23 (perm12 bl s.kd s.jd s.kj) s.jd

theorem reverse3 (bl : Blocked v (rows ρ i) B k j P Q T) : Blocked v (rows ρ i) B k j T Q P :=
  perm12 (s.cycle bl) s.kd s.jd s.kj

theorem UK : ¬Tables v ρ i B k j {x,y,z} {f,c} :=
  s.impossible_k s.novelU s.novelK s.onlyU s.onlyK

theorem JK (via : Via v ρ B j {x,y,b}) : ¬Tables v ρ i B k j {u,z} {f,c} :=
  s.impossible_k s.novelJ s.novelK (s.onlyJ via) s.onlyK

theorem LP : ¬Tables v ρ i B k j {f,b} {u,d} :=
  s.impossible_j s.novelL s.novelP s.onlyL s.onlyP

theorem NP (via : Via v ρ B k {x,b,z}) : ¬Tables v ρ i B k j {f,y} {u,d} :=
  s.impossible_j s.novelN s.novelP (s.onlyN via) s.onlyP

theorem reverse (bad : ¬Tables v ρ i B k j P Q) : ¬Tables v ρ i B k j Q P :=
  fun sold => bad (flip_pair s.kd s.jd s.kj sold)

variable (op : Contest v ρ i k j B c d u b x y f z U)
include op

theorem PK_test (shown : AtTable ρ i k j B U {u,d} {f,c}) :
    Tested v ρ i U {x,y,b} ∧ Tested v ρ i U {x,y,z} ∧ Tested v ρ i U {x,b,z} := by
  refine ⟨op.test shown (fun _ => Menu.left .PK) (fun _ => Menu.left .TK)
    (fun _ => (Menu.left .TP).swap) (s.cycle s.TPK),?_,?_⟩
  · exact op.test shown (fun _ => Menu.left .PK) (fun bad => (s.UK bad).elim)
      (fun _ => (Menu.left .UP).swap) (s.cycle s.UPK)
  exact op.test shown (fun _ => Menu.left .PK) (fun _ => Menu.left .SK)
    (fun _ => (Menu.left .SP).swap) (s.cycle s.SPK)

theorem TP_test (shown : AtTable ρ i k j B U {x,y,b} {u,d}) :
    Tested v ρ i U {f,c} :=
  op.test shown (fun _ => Menu.left .TP) (fun _ => (Menu.left .PK).swap)
    (fun _ => Menu.left .TK) s.TPK

theorem TK_test (shown : AtTable ρ i k j B U {x,y,b} {f,c}) :
    Tested v ρ i U {u,d} ∧ Tested v ρ i U {u,z} := by
  have via := s.via_J (shown.sold op.paid)
  exact ⟨op.test shown (fun _ => Menu.left .TK) (fun _ => Menu.left .PK)
    (fun _ => Menu.left .TP) (perm23 s.TPK s.jd),
    op.test shown (fun _ => Menu.left .TK) (fun bad => (s.JK via bad).elim)
    (fun _ => Menu.left (.TJ via)) (perm23 (s.TJK via) s.jd)⟩

theorem UP_test (shown : AtTable ρ i k j B U {x,y,z} {u,d}) :
    Tested v ρ i U {f,c} ∧ Tested v ρ i U {f,b} :=
  ⟨op.test shown (fun _ => Menu.left .UP) (fun _ => (Menu.left .PK).swap)
    (fun bad => (s.UK bad).elim) s.UPK,
   op.test shown (fun _ => Menu.left .UP) (fun bad => (s.LP bad).elim)
    (fun _ => Menu.left .UL) (perm23 s.ULP s.jd)⟩

theorem TJ_test (via : Via v ρ B j {x,y,b}) (shown : AtTable ρ i k j B U {x,y,b} {u,z}) :
    Tested v ρ i U {f,c} :=
  op.test shown (fun _ => Menu.left (.TJ via)) (fun bad => (s.reverse (s.JK via) bad).elim)
    (fun _ => Menu.left .TK) (s.TJK via)

theorem UL_test (shown : AtTable ρ i k j B U {x,y,z} {f,b}) :
    Tested v ρ i U {u,d} :=
  op.test shown (fun _ => Menu.left .UL) (fun bad => (s.reverse s.LP bad).elim)
    (fun _ => Menu.left .UP) s.ULP

theorem SK_test (shown : AtTable ρ i k j B U {x,b,z} {f,c}) :
    Tested v ρ i U {u,d} :=
  op.test shown (fun _ => Menu.left .SK) (fun _ => Menu.left .PK)
    (fun _ => Menu.left .SP) (perm23 s.SPK s.jd)

theorem SP_test (shown : AtTable ρ i k j B U {x,b,z} {u,d}) :
    Tested v ρ i U {f,c} :=
  op.test shown (fun _ => Menu.left .SP) (fun _ => (Menu.left .PK).swap)
    (fun _ => Menu.left .SK) s.SPK

theorem SP_N (ok : Permit v ρ i k B c d u b x y f z)
    (shown : AtTable ρ i k j B U {x,b,z} {u,d}) : Tested v ρ i U {f,y} :=
  op.test shown (fun _ => Menu.left .SP) (fun bad => (s.NP ok.1 bad).elim)
    (fun _ => Menu.left (.SN ok)) (perm23 (s.SNP ok.1) s.jd)

theorem SN_test (ok : Permit v ρ i k B c d u b x y f z)
    (shown : AtTable ρ i k j B U {x,b,z} {f,y}) : Tested v ρ i U {u,d} :=
  op.test shown (fun _ => Menu.left (.SN ok)) (fun bad => (s.reverse (s.NP ok.1) bad).elim)
    (fun _ => Menu.left .SP) (s.SNP ok.1)

end Arena
end
#print axioms Arena.contest
#print axioms Arena.PK_test
#print axioms Arena.TK_test
#print axioms Arena.TJ_test
#print axioms Arena.SP_N
#print axioms Arena.SN_test
end EFXNPlusFive.Homogeneous.Single
