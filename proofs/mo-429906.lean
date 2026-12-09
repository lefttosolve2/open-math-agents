import OMAStatements.S_mo_429906
import Mathlib

-- Problem: mo-429906
-- Upstream: https://mathoverflow.net/questions/429906
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux429906

open PowerSeries OMA.S_mo_429906

noncomputable def E : ℚ⟦X⟧ := PowerSeries.mk fun m : ℕ => (-1 : ℚ) ^ m / ((m + 1).factorial : ℚ)

theorem T_def : toddSeries = E⁻¹ := rfl

theorem TE : toddSeries * E = 1 := by
  rw [T_def]
  apply PowerSeries.inv_mul_cancel
  simp [E]

theorem XE : X * E = 1 - rescale (-1 : ℚ) (exp ℚ) := by
  ext n
  cases n with
  | zero =>
    simp only [coeff_zero_X_mul, map_sub, coeff_rescale, coeff_exp, coeff_one]
    simp
  | succ n =>
    simp only [coeff_succ_X_mul, E, coeff_mk, map_sub, coeff_rescale, coeff_exp, coeff_one]
    simp
    ring

theorem XdE : X * PowerSeries.derivative ℚ E = 1 - X * E - E := by
  ext n
  cases n with
  | zero => simp [E]
  | succ n =>
    simp only [coeff_succ_X_mul, E, coeff_mk, map_sub, coeff_derivative, coeff_one]
    simp [Nat.factorial_succ]
    field_simp
    ring

theorem key (k : ℕ) : X * PowerSeries.derivative ℚ (toddSeries ^ (k + 1)) =
    C (-(k + 1 : ℚ)) * (toddSeries ^ (k + 2) - X * toddSeries ^ (k + 1) - toddSeries ^ (k + 1)) := by
  rw [derivative_pow, T_def, derivative_inv', ← T_def]
  have h1 := XdE
  have h2 := TE
  simp only [map_neg, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel]
  linear_combination (-(k + 1 : ℚ⟦X⟧) * toddSeries ^ (k + 2)) * h1 +
    ((k + 1 : ℚ⟦X⟧) * (X * toddSeries ^ (k + 1) + toddSeries ^ (k + 1))) * h2

theorem diag (k : ℕ) : coeff k (toddSeries ^ (k + 1)) = 1 := by
  induction k with
  | zero => simp [T_def, E]
  | succ k ih =>
    have h := congrArg (coeff (k + 1)) (key k)
    rw [coeff_succ_X_mul, coeff_derivative, coeff_C_mul] at h
    simp only [map_sub, coeff_succ_X_mul] at h
    rw [ih] at h
    have hk : (k + 1 : ℚ) ≠ 0 := by positivity
    have : (k + 1 : ℚ) * (coeff (k + 1) (toddSeries ^ (k + 1 + 1)) - 1) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hk
    · linarith

theorem step (k n : ℕ) : toddSeries ^ (k + 2) * rescale ((n + 1 : ℕ) : ℚ) (exp ℚ) =
    toddSeries ^ (k + 2) * rescale (n : ℚ) (exp ℚ) +
      X * (toddSeries ^ (k + 1) * rescale ((n + 1 : ℕ) : ℚ) (exp ℚ)) := by
  have h1 := XE
  have h2 := TE
  have h3 : rescale ((n + 1 : ℕ) : ℚ) (exp ℚ) * rescale (-1 : ℚ) (exp ℚ) =
      rescale (n : ℚ) (exp ℚ) := by
    rw [exp_mul_exp_eq_exp_add]
    congr 2
    push_cast
    ring
  linear_combination -(toddSeries ^ (k + 2) * rescale ((n + 1 : ℕ) : ℚ) (exp ℚ)) * h1
    + toddSeries ^ (k + 2) * h3
    + (X * toddSeries ^ (k + 1) * rescale ((n + 1 : ℕ) : ℚ) (exp ℚ)) * h2

theorem part1 (k : ℕ) : ∀ n : ℕ,
    coeff k (toddSeries ^ (k + 1) * rescale (n : ℚ) (exp ℚ)) = (Nat.choose (n + k) k : ℚ) := by
  induction k with
  | zero =>
    intro n
    have h : constantCoeff (rescale (n : ℚ) (exp ℚ)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
      simp
    simp [T_def, E, h]
  | succ k ih =>
    intro n
    induction n with
    | zero =>
      have := diag (k + 1)
      simpa using this
    | succ n ihn =>
      rw [step, map_add, coeff_succ_X_mul, ihn, ih]
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by ring, Nat.choose_succ_succ]
      push_cast
      rw [show n + (k + 1) = n + 1 + k by ring]
      ring

theorem part2 (k n : ℕ) :
    Module.finrank ℚ (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℚ n) = Nat.choose (n + k) k := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := ℚ) (S := ℚ)
    {d : Fin (k + 1) →₀ ℕ | d.degree = n}).finrank_eq]
  have : Finite {d : Fin (k + 1) →₀ ℕ | d.degree = n} := Finsupp.finite_of_degree_eq n
  have := Fintype.ofFinite {d : Fin (k + 1) →₀ ℕ | d.degree = n}
  rw [Module.finrank_finsupp_self]
  have e : {d : Fin (k + 1) →₀ ℕ | d.degree = n} ≃ Sym (Fin (k + 1)) n :=
    Equiv.subtypeEquiv Multiset.toFinsupp.symm.toEquiv (by
      intro d
      simp [Finsupp.card_toMultiset, Finsupp.degree_eq_sum, Finsupp.sum_fintype])
  rw [Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show k + 1 + n - 1 = n + k by omega, Nat.choose_symm_add]

end OMA.Aux429906

theorem OMA.solution : type_of% @OMA.S_mo_429906.main := by
  intro k n
  exact ⟨OMA.Aux429906.part1 k n, OMA.Aux429906.part2 k n⟩
