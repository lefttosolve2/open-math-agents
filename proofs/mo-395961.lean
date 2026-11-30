import OMAStatements.S_mo_395961

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_395961.main := by
  let T : ℝ[X] → ℝ[X] := fun p => p.derivative - X * p.derivative.derivative
  let c : ℕ → ℝ := fun m => (1 - (m : ℝ)) * ((m : ℝ) + 1)
  have hT (q : ℝ[X]) (m : ℕ) : (T q).coeff m = c m * q.coeff (m + 1) := by
    cases m with
    | zero => simp [T, c, coeff_derivative]
    | succ m =>
      simp only [T, c, coeff_sub, coeff_X_mul, coeff_derivative, Nat.cast_succ]
      ring
  have hiter (p : ℝ[X]) (k m : ℕ) :
      (T^[k] p).coeff m = (∏ j ∈ Finset.range k, c (m + j)) * p.coeff (m + k) := by
    induction k generalizing p with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih]
      -- Apply the coefficient rule after the k iterates.
      rw [hT, Finset.prod_range_succ]
      simp only [Nat.add_zero, Nat.add_succ, c]
      ring
  intro _ p
  change (∀ k > p.natDegree, T^[k] p = 0) ∧
    ∀ m : ℕ, (∑ k ∈ Finset.range (p.natDegree + 1), (k.factorial : ℝ)⁻¹ • T^[k] p).coeff m =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        (k.factorial : ℝ)⁻¹ * ((∏ j ∈ Finset.range k, c (m + j)) * p.coeff (m + k))
  constructor
  · intro k hk
    ext m
    rw [hiter, coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · intro m
    simp only [finsetSum_coeff, coeff_smul, smul_eq_mul, hiter]
