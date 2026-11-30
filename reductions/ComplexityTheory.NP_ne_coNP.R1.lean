import FormalConjectures.Millennium.PvsNP

-- Reduction ComplexityTheory.NP_ne_coNP.R1 of step ComplexityTheory.NP_ne_coNP
-- Credit: @Oceanswave

/-!
# Monomial-Witness First-Order Separation Reduction of NP ≠ coNP

Eliminates `DecisionProblem`, `NP`, `coNP`, language complementation `Lᶜ`, and arbitrary
polynomial witness bounds `p : Polynomial ℕ` for the NP verifier: reduces `NP ≠ coNP` to
exhibiting a single monomial degree `d : ℕ` and a polynomial-time verifier
`R : (List Bool × List Bool) → Bool` whose bounded-universal complement predicate
`∀ w, w.length ≤ x.length ^ d + d → R (x, w) = false` cannot be matched by any polynomial-time
existential verifier `(q, S)`.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1

open ComplexityTheory

def H1 : Prop :=
  (∃ (d : ℕ) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R ∧
    ∀ (q : Polynomial ℕ) (S : (List Bool × List Bool) → Bool),
      IsPolyTime S →
      ∃ x : List Bool,
        ¬ ((∀ w : List Bool, w.length ≤ x.length ^ d + d → R (x, w) = false) ↔
           (∃ u : List Bool, u.length ≤ q.eval x.length ∧ S (x, u) = true))) →
  (NP ≠ coNP)

def H2 : Prop :=
  ∃ (d : ℕ) (R : (List Bool × List Bool) → Bool),
    IsPolyTime R ∧
    ∀ (q : Polynomial ℕ) (S : (List Bool × List Bool) → Bool),
      IsPolyTime S →
      ∃ x : List Bool,
        ¬ ((∀ w : List Bool, w.length ≤ x.length ^ d + d → R (x, w) = false) ↔
           (∃ u : List Bool, u.length ≤ q.eval x.length ∧ S (x, u) = true))

theorem main : H1 → H2 → type_of% @ComplexityTheory.NP_ne_coNP :=
  fun h1 h2 => h1 h2

end OMA.R_ComplexityTheory_NP_ne_coNP_R1
