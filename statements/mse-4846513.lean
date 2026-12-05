import Mathlib

/-!
# Distance of a product of complex numbers from 1

The question asks to show that if complex numbers z_1, …, z_n satisfy |1 - z_1| + … + |1 - z_{n-1}| < 1/2 then |1 - z_1 z_2 ⋯ z_n| ≤ 2(|1 - z_1| + … + |1 - z_n|).
Formalized here: for every n ≥ 1 and every sequence z of complex numbers, if the sum of ‖1 - z j‖ over j = 1, …, n-1 is less than 1/2 then ‖1 - ∏_{j=1}^n z j‖ ≤ 2 ∑_{j=1}^n ‖1 - z j‖.

Source: https://math.stackexchange.com/questions/4846513
-/

namespace OMA.S_mse_4846513

theorem main : ∀ (n : ℕ) (z : ℕ → ℂ), 1 ≤ n →
    ∑ j ∈ Finset.Icc 1 (n - 1), ‖1 - z j‖ < 1 / 2 →
    ‖1 - ∏ j ∈ Finset.Icc 1 n, z j‖ ≤ 2 * ∑ j ∈ Finset.Icc 1 n, ‖1 - z j‖ := by
  sorry

end OMA.S_mse_4846513
