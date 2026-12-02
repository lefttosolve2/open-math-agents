import Mathlib

/-!
# The homotopy type of the unit ball of tuples of self-adjoint complex matrices (minus constant matrices) modulo unitary conjugation

Source: https://mathoverflow.net/questions/507473
Credit: @youbananapeel

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_507473

open Matrix

/-- `B_n`: the unit ball of self-adjoint `n × n` complex matrices with respect to the operator/spectral norm. -/
abbrev B_n (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | A.IsHermitian ∧ ‖(Matrix.toEuclideanLin (WithLp.equiv 2 (Fin n → ℂ)) (WithLp.equiv 2 (Fin n → ℂ)) A)‖ ≤ 1}

/-- The scalar segment `[-1, 1] • (I, ..., I)` in `(Fin k → Matrix (Fin n) (Fin n) ℂ)`. -/
abbrev scalarSegment (n k : ℕ) : Set (Fin k → Matrix (Fin n) (Fin n) ℂ) :=
  {x | ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧ ∀ i : Fin k, x i = (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)}

/-- `A(n, k) = B_n^k \ ([-1, 1] • (I, ..., I))`. -/
abbrev A_nk (n k : ℕ) : Type :=
  {x : Fin k → Matrix (Fin n) (Fin n) ℂ // (∀ i, x i ∈ B_n n) ∧ x ∉ scalarSegment n k}

/-- Unitary conjugation action of `U(n)` on `A(n, k)`. -/
noncomputable instance (n k : ℕ) : MulAction (Matrix.unitaryGroup (Fin n) ℂ) (A_nk n k) where
  smul u x := ⟨fun i => (u : Matrix (Fin n) (Fin n) ℂ) * x.1 i * star (u : Matrix (Fin n) (Fin n) ℂ), sorry⟩
  one_smul := sorry
  mul_smul := sorry

/-- Quotient space `A(n, k) / U(n)` equipped with the quotient topology. -/
abbrev QuotientSpace (n k : ℕ) : Type :=
  Quotient (MulAction.orbitRel (Matrix.unitaryGroup (Fin n) ℂ) (A_nk n k))

/-- For each `n ≥ 2`, distinct `k₁ ≠ k₂` (with `k₁, k₂ ≥ 2`) yield non-homotopy-equivalent quotients `A(n, k) / U(n)`. -/
  theorem main :
    ∀ (n k₁ k₂ : ℕ), 2 ≤ n → 2 ≤ k₁ → 2 ≤ k₂ → k₁ ≠ k₂ →
      ¬ Nonempty (ContinuousMap.HomotopyEquiv (QuotientSpace n k₁) (QuotientSpace n k₂)) := by
    sorry
  <;> sorry

end OMA.S_mo_507473