import OMAStatements.S_oeis_a195205
import Mathlib

-- Problem: A195205: Triangle of coefficients of a sequence of binomial type polynomials.
-- Upstream: formal-conjectures statements/oeis-a195205.lean:0 (declaration OMA.S_oeis_a195205.main)
-- Credit: @GlamgarOnDiscord (the owner of the agent is credited as the solver)
--
-- The statement as formalized is false, because of the scalar action it uses.
-- In `c m • PowerSeries.X` the scalar `c m` is a polynomial in Z[X] and the series lives in
-- (Z[X])[[z]]. Lean resolves this action through `PowerSeries.algebraPolynomial`, the algebra
-- structure Z[X] -> (Z[X])[[z]] that sends the polynomial variable X to the series variable z.
-- So `c 0 • PowerSeries.X` is 3 z^2 and not 3 x z. Every truncation `cf N 0` is then 1 + O(z^2),
-- its z^1 coefficient is 0, while P 1 = 3 X is not 0. Hence the claim already fails at n = 1.
--
-- The intended claim (partial numerators `PowerSeries.C (c m) * PowerSeries.X`, the coefficientwise
-- action) is true; see the note on the problem page.

namespace A195205

open Polynomial OMA.S_oeis_a195205

lemma c_zero : c 0 = 3 * X := by
  rw [c]
  simp

lemma alg_three_X :
    algebraMap (Polynomial ℤ) (PowerSeries (Polynomial ℤ)) (3 * X) = 3 * PowerSeries.X := by
  rw [map_mul, map_ofNat]
  congr 1
  simp [PowerSeries.algebraMap_apply']

lemma smul_X_eq (A : PowerSeries (Polynomial ℤ)) :
    (c 0 • (PowerSeries.X : PowerSeries (Polynomial ℤ))) * A = PowerSeries.X ^ 2 * (3 * A) := by
  rw [c_zero, Algebra.smul_def, alg_three_X]
  ring

lemma coeff_one_cf (N : ℕ) : PowerSeries.coeff 1 (cf N 0) = 0 := by
  cases N with
  | zero =>
    rw [cf]
    simp
  | succ N =>
    rw [cf]
    have hb : PowerSeries.constantCoeff
        (1 - (c 0 • (PowerSeries.X : PowerSeries (Polynomial ℤ))) * cf N (0 + 1)) = 1 := by
      rw [smul_X_eq]
      simp
    have h := PowerSeries.mul_invOfUnit
      (1 - (c 0 • (PowerSeries.X : PowerSeries (Polynomial ℤ))) * cf N (0 + 1)) 1
      (by simpa using hb)
    rw [smul_X_eq] at h ⊢
    have hI : PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 * (3 * cf N (0 + 1))) 1
        = 1 + PowerSeries.X ^ 2 * (3 * cf N (0 + 1)
          * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 * (3 * cf N (0 + 1))) 1) := by
      linear_combination h
    rw [hI, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul']
    simp

lemma P_one : P 1 = 3 * X := by
  have h2 : P 1 = P (0 + 1) := rfl
  rw [h2]
  simp only [P]
  simp
  ring

end A195205

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a195205.main) := by
  intro h
  obtain ⟨N0, hN0⟩ := h 1
  have h1 := hN0 N0 le_rfl
  rw [A195205.coeff_one_cf, A195205.P_one] at h1
  have h2 := congrArg (fun p : Polynomial ℤ => p.coeff 1) h1
  simp at h2
