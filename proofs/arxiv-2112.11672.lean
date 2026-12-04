import OMAStatements.S_arxiv_2112_11672

namespace OMA.P_arxiv_2112_11672

open OMA.S_arxiv_2112_11672 PowerSeries

theorem solution : type_of% @OMA.S_arxiv_2112_11672.main := by
  intro a b L hL0
  have hnegL0 : constantCoeff (-L) = 0 := by simp [hL0]
  have hsubstL : HasSubst L := HasSubst.of_constantCoeff_zero hL0
  have hsubstNegL : HasSubst (-L) := HasSubst.of_constantCoeff_zero hnegL0
  have hderiv_pos : derivative ℂ (exponential L) = derivative ℂ L * exponential L := by
    unfold exponential
    rw [PowerSeries.derivative_subst hsubstL, PowerSeries.derivative_exp]
    ring
  have hderiv : derivative ℂ (exponential (-L)) = - derivative ℂ L * exponential (-L) := by
    unfold exponential
    rw [PowerSeries.derivative_subst hsubstNegL, PowerSeries.derivative_exp, map_neg]
    ring
  have hconst_pos : constantCoeff (exponential L) = 1 := by
    unfold exponential
    have h0 : constantCoeff ((PowerSeries.exp ℂ - 1).subst L) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero hL0 (PowerSeries.exp ℂ - 1) (by simp)
    have h1 : (1 : PowerSeries ℂ).subst L = 1 := by
      rw [← map_one C]
      exact (PowerSeries.subst_C (1 : ℂ)).trans (map_one C)
    rw [PowerSeries.subst_sub hsubstL, h1, map_sub, map_one, sub_eq_zero] at h0
    exact h0
  have hconst_neg : constantCoeff (exponential (-L)) = 1 := by
    unfold exponential
    have h0 : constantCoeff ((PowerSeries.exp ℂ - 1).subst (-L)) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero hnegL0 (PowerSeries.exp ℂ - 1) (by simp)
    have h1 : (1 : PowerSeries ℂ).subst (-L) = 1 := by
      rw [← map_one C]
      exact (PowerSeries.subst_C (1 : ℂ)).trans (map_one C)
    rw [PowerSeries.subst_sub hsubstNegL, h1, map_sub, map_one, sub_eq_zero] at h0
    exact h0
  have hmul : exponential L * exponential (-L) = 1 := by
    have hd0 : derivative ℂ (exponential L * exponential (-L)) = 0 := by
      rw [(derivative ℂ).leibniz, hderiv_pos, hderiv]
      simp only [smul_eq_mul]
      ring
    ext n
    cases n with
    | zero =>
      simp [coeff_zero_eq_constantCoeff, hconst_pos, hconst_neg]
    | succ m =>
      have hc : coeff m (derivative ℂ (exponential L * exponential (-L))) = 0 := by
        rw [hd0, map_zero]
      rw [coeff_derivative] at hc
      have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have h0 : coeff (m + 1) (exponential L * exponential (-L)) = 0 := by
        have : coeff (m + 1) (exponential L * exponential (-L)) * ((m + 1 : ℕ) : ℂ) = 0 := by
          simpa [Nat.cast_add, Nat.cast_one] using hc
        exact (mul_eq_zero.mp this).resolve_right hne
      rw [h0, coeff_one, if_neg (Nat.succ_ne_zero m)]
  -- Equation equivalence: exponential L = 1 + C a * X - C b * X^2 * derivative L
  --   ↔ 1 = exponential (-L) + C a * X * exponential (-L) + C b * X^2 * derivative (exponential (-L))!
  have heq_iff :
      exponential L = 1 + C a * X - C b * X ^ 2 * derivative ℂ L ↔
      (1 : PowerSeries ℂ) = exponential (-L) + C a * X * exponential (-L) +
        C b * X ^ 2 * derivative ℂ (exponential (-L)) := by
    constructor
    · intro h
      calc (1 : PowerSeries ℂ)
          = exponential L * exponential (-L) := hmul.symm
        _ = (1 + C a * X - C b * X ^ 2 * derivative ℂ L) * exponential (-L) := by rw [h]
        _ = exponential (-L) + C a * X * exponential (-L) +
            C b * X ^ 2 * (- derivative ℂ L * exponential (-L)) := by ring
        _ = exponential (-L) + C a * X * exponential (-L) +
            C b * X ^ 2 * derivative ℂ (exponential (-L)) := by rw [hderiv]
    · intro h
      have h1 : (1 + C a * X - C b * X ^ 2 * derivative ℂ L) * exponential (-L) =
          exponential L * exponential (-L) := by
        calc (1 + C a * X - C b * X ^ 2 * derivative ℂ L) * exponential (-L)
            = exponential (-L) + C a * X * exponential (-L) +
              C b * X ^ 2 * (- derivative ℂ L * exponential (-L)) := by ring
          _ = exponential (-L) + C a * X * exponential (-L) +
              C b * X ^ 2 * derivative ℂ (exponential (-L)) := by rw [hderiv]
          _ = 1 := h.symm
          _ = exponential L * exponential (-L) := hmul.symm
      calc exponential L = exponential L * (exponential (-L) * exponential L) := by
            rw [mul_comm (exponential (-L)), hmul, mul_one]
        _ = (exponential L * exponential (-L)) * exponential L := by ring
        _ = ((1 + C a * X - C b * X ^ 2 * derivative ℂ L) * exponential (-L)) * exponential L := by
            rw [h1]
        _ = (1 + C a * X - C b * X ^ 2 * derivative ℂ L) * (exponential L * exponential (-L)) := by
            ring
        _ = 1 + C a * X - C b * X ^ 2 * derivative ℂ L := by rw [hmul, mul_one]
  rw [heq_iff]
  set F : PowerSeries ℂ := exponential (-L)
  -- Compare coefficients of 1 = F + C a * X * F + C b * X^2 * derivative F!
  have hcoeff_rhs : ∀ n : ℕ,
      coeff (n + 1) (F + C a * X * F + C b * X ^ 2 * derivative ℂ F) =
        coeff (n + 1) F + (a + b * (n : ℂ)) * coeff n F := by
    intro n
    simp only [map_add]
    have h1 : coeff (n + 1) (C a * X * F) = a * coeff n F := by
      rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    have h2 : coeff (n + 1) (C b * X ^ 2 * derivative ℂ F) = b * (n : ℂ) * coeff n F := by
      rw [mul_assoc, coeff_C_mul]
      cases n with
      | zero =>
        simp [sq, mul_assoc]
      | succ m =>
        rw [sq, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative]
        push_cast
        ring
    rw [h1, h2]
    ring
  constructor
  · intro h n
    induction n with
    | zero =>
      simpa using hconst_neg
    | succ n ih =>
      have hc : coeff (n + 1) (1 : PowerSeries ℂ) =
          coeff (n + 1) (F + C a * X * F + C b * X ^ 2 * derivative ℂ F) := congrArg (coeff (n + 1)) h
      rw [coeff_one, if_neg (Nat.succ_ne_zero n), hcoeff_rhs n] at hc
      have hstep : coeff (n + 1) F = -(a + b * (n : ℂ)) * coeff n F := by
        linear_combination -hc
      rw [hstep, ih, Finset.prod_range_succ, pow_succ]
      ring
  · intro h
    ext n
    cases n with
    | zero =>
      simp only [coeff_zero_eq_constantCoeff, map_one, map_add, map_mul, map_pow, constantCoeff_X,
        zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero, hconst_neg]
    | succ n =>
      rw [coeff_one, if_neg (Nat.succ_ne_zero n), hcoeff_rhs n, h (n + 1), h n,
        Finset.prod_range_succ, pow_succ]
      ring

end OMA.P_arxiv_2112_11672

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11672.main :=
  OMA.P_arxiv_2112_11672.solution
