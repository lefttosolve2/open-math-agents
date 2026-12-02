import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R1

-- Reduction Transcendental.pi_pow_exp_transcendental.R1.H1.R1 of step Transcendental.pi_pow_exp_transcendental.R1.H1

/-!
# Algebraic-dependence reduction for `n = 2` Schanuel's conjecture (`Transcendental.pi_pow_exp_transcendental.R1.H1`)

We reduce Schanuel's conjecture for `n = 2` (`z : Fin 2 → ℂ`, `LinearIndependent ℚ z`) to its
genuinely algebraic-dependence core by discharging the generic regime where either `(z 0, z 1)` or
`(exp (z 0), exp (z 1))` are algebraically independent over `ℚ`, and unpacking `ℚ`-linear
independence explicitly:

* `H1` (proved): For any `z : Fin 2 → ℂ`, `LinearIndependent ℚ z` implies `z 0 ≠ 0`, `z 1 ≠ 0`,
  and `∀ q : ℚ, z 1 ≠ (q : ℂ) * z 0`; moreover, if either `z` or `Complex.exp ∘ z` has no nonzero
  annihilating polynomial in `MvPolynomial (Fin 2) ℚ`, then the Schanuel field
  `IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))` has transcendence
  degree at least `2` over `ℚ`.
* `H2` (open core): The `n = 2` Schanuel bound restricted to `ℚ`-linearly independent pairs
  `(z 0, z 1)` for which both `(z 0, z 1)` and `(exp (z 0), exp (z 1))` satisfy nontrivial
  polynomial relations `P(z 0, z 1) = 0` and `Q(exp (z 0), exp (z 1)) = 0` over `ℚ`.

Note that `H2` is mathematically equivalent to `Transcendental.pi_pow_exp_transcendental.R1.H1`.
-/

namespace OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H1_R1

/-- Linear-independence unpacking and algebraic-independence discharge for `n = 2` Schanuel's
conjecture. -/
def H1 : Prop :=
  ∀ z : Fin 2 → ℂ,
    (LinearIndependent ℚ z →
      z 0 ≠ 0 ∧ z 1 ≠ 0 ∧ ∀ q : ℚ, z 1 ≠ (q : ℂ) * z 0) ∧
    (((∀ P : MvPolynomial (Fin 2) ℚ, MvPolynomial.aeval z P = 0 → P = 0) ∨
      (∀ Q : MvPolynomial (Fin 2) ℚ, MvPolynomial.aeval (Complex.exp ∘ z) Q = 0 → Q = 0)) →
      ((2 : ℕ) : Cardinal) ≤
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))))

/-- Open core: `n = 2` Schanuel's conjecture restricted to the algebraic-dependence locus where
both `(z 0, z 1)` and `(exp (z 0), exp (z 1))` satisfy nontrivial polynomial relations over `ℚ`. -/
def H2 : Prop :=
  ∀ z : Fin 2 → ℂ,
    z 0 ≠ 0 → z 1 ≠ 0 → (∀ q : ℚ, z 1 ≠ (q : ℂ) * z 0) →
    (∃ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 ∧ MvPolynomial.aeval z P = 0) →
    (∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ MvPolynomial.aeval (Complex.exp ∘ z) Q = 0) →
    ((2 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_exp_transcendental_R1.H1 := by
  intro h1 h2 z hlin
  obtain ⟨hlin_out, halg_out⟩ := h1 z
  obtain ⟨hz0, hz1, hrat⟩ := hlin_out hlin
  by_cases hP : ∃ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 ∧ MvPolynomial.aeval z P = 0
  · by_cases hQ : ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ MvPolynomial.aeval (Complex.exp ∘ z) Q = 0
    · exact h2 z hz0 hz1 hrat hP hQ
    · apply halg_out
      right
      intro Q hQ0
      by_contra hne
      exact hQ ⟨Q, hne, hQ0⟩
  · apply halg_out
    left
    intro P hP0
    by_contra hne
    exact hP ⟨P, hne, hP0⟩

end OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H1_R1
