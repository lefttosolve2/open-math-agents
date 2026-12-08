import Mathlib

/-!
# The first Duhamel term does not control the difference of unitary groups
Source: https://mathoverflow.net/questions/474279

For bounded self-adjoint operators `H₀, H₁` on a complex Hilbert space, put
`U H t = exp(-i t H)` and
`T₁ t = ∫₀ᵗ exp(-i (t-s) H₀) (H₁ - H₀) exp(-i s H₀) ds`.
The asker conjectures that there is NO absolute constant `C` with
`sup_{|t|<1} ‖U H₀ t - U H₁ t‖ ≤ C sup_{|t|<1} ‖T₁ t‖`.
The claim below (stated with an arbitrary uniform bound `M` for `‖T₁ t‖` on `(-1,1)`, which
is equivalent to the supremum inequality) says that no such constant `C` exists, i.e. the
conjecture is true; the counterexamples are two-level systems (a resonant, Rabi type
perturbation), which already live on a Hilbert space of dimension 2.
-/

namespace OMA.S_mo_474279

/-- The unitary group `t ↦ exp(-i t A)` of a bounded operator `A`. -/
noncomputable def U {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ))) • A)

/-- The first order Duhamel term `T₁(t)`. -/
noncomputable def T₁ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (H₀ H₁ : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  ∫ s in (0 : ℝ)..t, U H₀ (t - s) * (H₁ - H₀) * U H₀ s

theorem main : ¬ ∃ C : ℝ, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (H₀ H₁ : H →L[ℂ] H), IsSelfAdjoint H₀ → IsSelfAdjoint H₁ →
    ∀ M : ℝ, (∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖T₁ H₀ H₁ t‖ ≤ M) →
      ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖U H₀ t - U H₁ t‖ ≤ C * M := by
  sorry

end OMA.S_mo_474279
