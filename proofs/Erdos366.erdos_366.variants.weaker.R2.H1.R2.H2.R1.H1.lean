import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1

/-! Lifting the quadratic cofactor identity to the cubic norm-1 equation.

With `δ = B V^3 - A U^3` two polynomial identities hold over `ℤ`:
`x₀^2 - A B x₁ x₂ = δ^4` and `x₀^3 + A B^2 x₁^3 + A^2 B x₂^3 - 3 A B x₀ x₁ x₂ = δ^6`.
The hypothesis forces `δ^4 = 1`, hence `δ^2 = 1` (as `δ^2 ≥ 0`) and `δ^6 = 1`. -/

namespace Erdos366CofactorLift

/-- An integer whose fourth power is `1` has square `1`. -/
theorem sq_eq_one_of_pow_four_eq_one {d : ℤ} (h : d ^ 4 = 1) : d ^ 2 = 1 := by
  have h0 : 0 ≤ d ^ 2 := sq_nonneg d
  have h1 : (d ^ 2 - 1) * (d ^ 2 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linear_combination h2
  · linarith

/-- The lifting statement over `ℤ`. -/
theorem lift_int (a b u v : ℤ)
    (h : (b ^ 2 * v ^ 6 + a ^ 2 * u ^ 6 + 7 * a * b * u ^ 3 * v ^ 3) ^ 2 =
      a * b * (3 * u * v ^ 2 * (b * v ^ 3 + 2 * a * u ^ 3)) *
        (3 * u ^ 2 * v * (2 * b * v ^ 3 + a * u ^ 3)) + 1) :
    (b ^ 2 * v ^ 6 + a ^ 2 * u ^ 6 + 7 * a * b * u ^ 3 * v ^ 3) ^ 3 +
        a * b ^ 2 * (3 * u * v ^ 2 * (b * v ^ 3 + 2 * a * u ^ 3)) ^ 3 +
        a ^ 2 * b * (3 * u ^ 2 * v * (2 * b * v ^ 3 + a * u ^ 3)) ^ 3 =
      3 * a * b * (b ^ 2 * v ^ 6 + a ^ 2 * u ^ 6 + 7 * a * b * u ^ 3 * v ^ 3) *
          (3 * u * v ^ 2 * (b * v ^ 3 + 2 * a * u ^ 3)) *
          (3 * u ^ 2 * v * (2 * b * v ^ 3 + a * u ^ 3)) + 1 := by
  have h4 : (b * v ^ 3 - a * u ^ 3) ^ 4 = 1 := by linear_combination h
  have h2 : (b * v ^ 3 - a * u ^ 3) ^ 2 = 1 := sq_eq_one_of_pow_four_eq_one h4
  linear_combination ((b * v ^ 3 - a * u ^ 3) ^ 4 + (b * v ^ 3 - a * u ^ 3) ^ 2 + 1) * h2

end Erdos366CofactorLift

/-- Cast the hypothesis to `ℤ`, apply the integer lifting lemma, and cast back. -/
theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1.H1 := by
  intro A B U V
  dsimp only
  intro h
  have hz := Erdos366CofactorLift.lift_int A B U V (by exact_mod_cast h)
  exact_mod_cast hz
