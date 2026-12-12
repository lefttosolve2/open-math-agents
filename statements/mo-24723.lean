import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.End

/-!
# A chain of monoids acting on their predecessors

Source: https://mathoverflow.net/questions/24723
Credit: question by supercooldave, solution by @siddsg7. The one-step
semidirect product also occurs in @Volkopat's statement proposal #226691.

An answer to the request for natural equations and degeneracy criteria.
Use the ordinary semidirect product rule at every adjacent pair, with
no direct interaction between more distant levels. On programs only the
bottom coordinate acts directly. A finite tower can be padded above by
one-element monoids acting by the identity.

The two displayed local laws of the question describe successive actions
by multiplicative maps. With unit laws these are representations in
endomorphism monoids. Even then the whole product need not work.
We give an exact criterion, deriving even the local laws from the global
ones. Each higher action must preserve the transformation induced on
the level below its target. When the actions distinguish their actors,
all positive levels must collapse. Two examples show that the extra
equations are independent of the local laws and that without faithfulness
every single level can act nontrivially in a coherent tower.
-/

namespace OMA.S_mo_24723

abbrev Tower (M : ℕ → Type) := (i : ℕ) → M i
abbrev Actions (M : ℕ → Type) := (i : ℕ) → M (i+1) → M i → M i

variable {M : ℕ → Type} [∀ i, Monoid (M i)] {P : Type}
variable (A : Actions M) (B : M 0 → P → P)

/-- Simultaneous semidirect multiplication on the entire tower. -/
def combine (x y : Tower M) : Tower M := fun i => x i * A i (x (i+1)) (y i)

def neutral (M : ℕ → Type) [∀ i, Monoid (M i)] : Tower M := fun _ => 1

/-- Endomorphism actions and the action on programs, with unit laws explicit. -/
structure LocalLaws : Prop where
  actOne : ∀ i x, A i 1 x = x
  mapOne : ∀ i a, A i a 1 = 1
  actMul : ∀ i a b x, A i (a*b) x = A i a (A i b x)
  mapMul : ∀ i a x y, A i a (x*y) = A i a x * A i a y
  baseOne : ∀ p, B 1 p = p
  baseMul : ∀ a b p, B (a*b) p = B a (B b p)

/-- A sequence of representations in the ordinary endomorphism monoids. -/
def Represented : Prop :=
  ∃ (F : ∀ i, M (i+1) →* Monoid.End (M i)) (G : M 0 →* Function.End P),
    A = (fun i a x => F i a x) ∧ B = (fun a p => G a p)

/-- The two forms of the same compatibility law, including the bottom step. -/
structure Compatible : Prop where
  higher : ∀ i h a x, A i (A (i+1) h a) x = A i a x
  bottom : ∀ h a p, B (A 0 h a) p = B a p

/-- Ordinary monoid axioms on the product and ordinary action axioms on P. -/
structure ProductLaws : Prop where
  left : ∀ x, combine A (neutral M) x = x
  right : ∀ x, combine A x (neutral M) = x
  assoc : ∀ x y z, combine A (combine A x y) z = combine A x (combine A y z)
  identity : ∀ p, B (neutral M 0) p = p
  compose : ∀ (x y : Tower M) p, B (combine A x y 0) p = B (x 0) (B (y 0) p)

structure Faithful : Prop where
  higher : ∀ i, Function.Injective (A i)
  bottom : Function.Injective B

def Claim : Prop :=
  (∀ (M : ℕ → Type) [∀ i, Monoid (M i)] (P : Type) (A : Actions M) (B : M 0 → P → P),
    (LocalLaws A B ↔ Represented A B) ∧
    (ProductLaws A B ↔ LocalLaws A B ∧ Compatible A B) ∧
    (ProductLaws A B → Faithful A B → ∀ i, Subsingleton (M (i+1)))) ∧
  (∃ (A : Actions (fun _ => ℕ)) (B : ℕ → ℕ → ℕ), LocalLaws A B ∧ ¬ProductLaws A B) ∧
  (∃ (A : Actions (fun _ => ℕ × ℕ)) (B : ℕ × ℕ → ℕ → ℕ),
    ProductLaws A B ∧ (∀ i, ∃ a x, A i a x ≠ x) ∧ ∃ a p, B a p ≠ p)

theorem main : Claim := by
  sorry

end OMA.S_mo_24723
