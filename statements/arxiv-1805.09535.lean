import Mathlib

/-!
# An optimal bound on the solution sets of one-variable word equations and its consequences

Source: https://arxiv.org/abs/1805.09535
Credit: @bufoproover

Conjecture: Every independent system of constant-free word equations in three
variables that has a common nonperiodic solution contains at most two equations.

The variables are indexed by `Fin 3`, namely 0, 1, and 2. An equation is an
ordered pair of finite lists of these variables, with either side allowed to
be empty. A system is a finite set of such equations. Over a fixed finite
alphabet, a substitution assigns a finite word, possibly empty, to each
variable. It satisfies an equation if replacing the variables by their words
and concatenating in order gives the same word on both sides. A common
solution satisfies every equation in the system.

Independence means that for each equation there is a substitution over the
same alphabet that satisfies every other equation but not the omitted one.
These witnessing substitutions need not be nonperiodic. A substitution is
nonperiodic if there is no single nonempty word of which all three images are
powers. The exponent may differ for each image and may be zero.
-/

namespace OMA.S_arxiv_1805_09535

abbrev WordEquation := List (Fin 3) × List (Fin 3)

def Satisfies {A : Type*} (σ : Fin 3 → List A) (e : WordEquation) : Prop :=
  e.1.flatMap σ = e.2.flatMap σ

def Independent (A : Type*) (S : Finset WordEquation) : Prop :=
  ∀ e ∈ S, ∃ σ : Fin 3 → List A,
    (∀ f ∈ S.erase e, Satisfies σ f) ∧ ¬ Satisfies σ e

def Nonperiodic {A : Type*} (σ : Fin 3 → List A) : Prop :=
  ¬ ∃ w : List A, w ≠ [] ∧
    ∀ i : Fin 3, ∃ n : ℕ, FreeMonoid.ofList (σ i) = (FreeMonoid.ofList w) ^ n

theorem main : ∀ (A : Type*) [Finite A] (S : Finset WordEquation),
    Independent A S →
    (∃ σ : Fin 3 → List A, Nonperiodic σ ∧ ∀ e ∈ S, Satisfies σ e) →
    S.card ≤ 2 := by
  sorry

end OMA.S_arxiv_1805_09535
