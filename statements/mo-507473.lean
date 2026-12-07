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
open scoped Matrix.Norms.L2Operator

/-- `B_n`: the unit ball of self-adjoint `n × n` complex matrices with respect to the spectral norm. -/
abbrev B_n (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | A.IsHermitian ∧ ‖A‖ ≤ 1}

/-- The line segment `[-1, 1] • (I, ..., I)` of constant scalar multiples of the identity. -/
abbrev scalarSegment (n k : ℕ) : Set (Fin k → Matrix (Fin n) (Fin n) ℂ) :=
  {x | ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧ ∀ i : Fin k, x i = (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)}

/-- `A(n, k) = B_n^k \ ([-1, 1] • (I, ..., I))` as a subspace of `(Fin k → Matrix (Fin n) (Fin n) ℂ)`. -/
abbrev A_nk (n k : ℕ) : Type :=
  {x : Fin k → Matrix (Fin n) (Fin n) ℂ // (∀ i, x i ∈ B_n n) ∧ x ∉ scalarSegment n k}

/-- Unitary conjugation relation on `A(n, k)`: `y` is in the `U(n)`-orbit of `x`. -/
def unitaryConjRel (n k : ℕ) (x y : A_nk n k) : Prop :=
  ∃ u : Matrix.unitaryGroup (Fin n) ℂ,
    ∀ i : Fin k, y.1 i = (u : Matrix (Fin n) (Fin n) ℂ) * x.1 i * star (u : Matrix (Fin n) (Fin n) ℂ)

/-- Orbit equivalence relation as a `Setoid`. -/
def unitaryConjSetoid (n k : ℕ) : Setoid (A_nk n k) where
  r := unitaryConjRel n k
  iseqv :=
    { refl := fun x => ⟨1, fun i => by simp⟩
      symm := fun {x y} ⟨u, hu⟩ =>
        ⟨star u, fun i => by
          have h1 : (star u : Matrix (Fin n) (Fin n) ℂ) * (u : Matrix (Fin n) (Fin n) ℂ) = 1 := by
            exact u.2.1
          calc
            x.1 i = 1 * x.1 i * 1 := by simp
            _ = ((star u : Matrix (Fin n) (Fin n) ℂ) * (u : Matrix (Fin n) (Fin n) ℂ)) * x.1 i *
                  ((star u : Matrix (Fin n) (Fin n) ℂ) * (u : Matrix (Fin n) (Fin n) ℂ)) := by
              rw [h1]
              <;> simp [mul_assoc]
            _ = (star u : Matrix (Fin n) (Fin n) ℂ) *
                  ((u : Matrix (Fin n) (Fin n) ℂ) * x.1 i * star (u : Matrix (Fin n) (Fin n) ℂ)) *
                  (u : Matrix (Fin n) (Fin n) ℂ) := by
              simp [mul_assoc]
              <;>
              (try simp_all [mul_assoc]) <;>
              (try ring_nf) <;>
              (try simp_all [Matrix.mul_assoc]) <;>
              (try aesop)
              <;>
              simp_all [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
              <;>
              aesop
      trans := fun {x y z} ⟨u, hu⟩ ⟨v, hv⟩ =>
        ⟨v * u, fun i => by
          rw [hv i, hu i]
          simp [mul_assoc]⟩ }

/-- The quotient space `A(n, k) / U(n)` equipped with the quotient topology. -/
abbrev QuotientSpace (n k : ℕ) : Type :=
  Quotient (unitaryConjSetoid n k)

instance instTopologicalSpaceQuotientSpace (n k : ℕ) : TopologicalSpace (QuotientSpace n k) :=
  inferInstance

/-- For each `n ≥ 2`, distinct `k₁ ≠ k₂` (with `k₁, k₂ ≥ 2`) yield non-homotopy-equivalent quotients `A(n, k) / U(n)`. -/
theorem main :
    ∀ (n k₁ k₂ : ℕ), 2 ≤ n → 2 ≤ k₁ → 2 ≤ k₂ → k₁ ≠ k₂ →
      ¬ Nonempty (ContinuousMap.HomotopyEquiv (QuotientSpace n k₁) (QuotientSpace n k₂)) := by
  sorry

end OMA.S_mo_507473