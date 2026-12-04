import OMAStatements.S_arxiv_2112_11672

namespace OMA.S_arxiv_2112_11672

open PowerSeries

private theorem exponential_constant (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    constantCoeff (exponential L) = 1 := by
  have hs := HasSubst.of_constantCoeff_zero' hL
  have h := constantCoeff_subst_eq_zero hL (exp ℂ - 1) (by simp)
  have hOne : (1 : PowerSeries ℂ).subst L = 1 := by
    rw [← coe_substAlgHom hs, map_one]
  rw [subst_sub hs, hOne, map_sub, map_one, sub_eq_zero] at h
  exact h

private theorem exponential_derivative (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    derivative ℂ (exponential L) = exponential L * derivative ℂ L := by
  unfold exponential
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hL), derivative_exp]

private theorem exponential_mul_negative (L : PowerSeries ℂ) (hL : constantCoeff L = 0) :
    exponential L * exponential (-L) = 1 := by
  have hNeg : constantCoeff (-L) = 0 := by rw [map_neg, hL, neg_zero]
  apply derivative.ext
  · rw [(derivative ℂ).leibniz, exponential_derivative L hL, exponential_derivative (-L) hNeg,
      map_neg, derivative_one]
    ring
  · rw [map_mul, exponential_constant L hL, exponential_constant (-L) hNeg, one_mul, map_one]

private theorem coefficient_equation (a b : ℂ) (F : PowerSeries ℂ) (n : ℕ) :
    coeff (n + 1) (F + C a * (X * F) + C b * (X ^ 2 * derivative ℂ F)) =
      coeff (n + 1) F + (a + b * (n : ℂ)) * coeff n F := by
  have hShift : coeff (n + 1) (X ^ 2 * derivative ℂ F) = (n : ℂ) * coeff n F := by
    rw [pow_two, mul_assoc, coeff_succ_X_mul]
    cases n with
    | zero => simp
    | succ k =>
      rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  simp only [map_add, coeff_C_mul, coeff_succ_X_mul, hShift]
  ring

private theorem series_eq_iff_coefficients (a b : ℂ) (F : PowerSeries ℂ)
    (hF : constantCoeff F = 1) :
    F + C a * (X * F) + C b * (X ^ 2 * derivative ℂ F) = 1 ↔
      ∀ n : ℕ, coeff n F = (-1 : ℂ) ^ n * ∏ m ∈ Finset.range n, (a + b * (m : ℂ)) := by
  have hProduct (n : ℕ) :
      (-1 : ℂ) ^ (n + 1) * ∏ m ∈ Finset.range (n + 1), (a + b * (m : ℂ)) =
        -(a + b * (n : ℂ)) * ((-1 : ℂ) ^ n * ∏ m ∈ Finset.range n, (a + b * (m : ℂ))) := by
    rw [pow_succ, Finset.prod_range_succ]
    ring
  constructor
  · intro h n
    induction n with
    | zero => simp [hF]
    | succ n ih =>
      have hn := congrArg (coeff (n + 1)) h
      rw [coefficient_equation, coeff_one, if_neg (Nat.succ_ne_zero n)] at hn
      rw [hProduct, ← ih, neg_mul]
      exact eq_neg_of_add_eq_zero_left hn
  · intro h
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [hF]
    | succ n =>
      rw [coefficient_equation, coeff_one, if_neg (Nat.succ_ne_zero n)]
      rw [h (n + 1), h n, hProduct]
      ring

end OMA.S_arxiv_2112_11672

open PowerSeries OMA.S_arxiv_2112_11672

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11672.main := by
  intro a b L hL
  have hNeg : constantCoeff (-L) = 0 := by rw [map_neg, hL, neg_zero]
  let F := exponential (-L)
  have hInv : exponential L * F = 1 := exponential_mul_negative L hL
  have hRev : F * exponential L = 1 := (mul_comm _ _).trans hInv
  have hDerivative : derivative ℂ F = F * -derivative ℂ L := by
    dsimp only [F]
    rw [exponential_derivative (-L) hNeg, map_neg]
  have hMul :
      (1 + C a * X - C b * X ^ 2 * derivative ℂ L) * F =
        F + C a * (X * F) + C b * (X ^ 2 * derivative ℂ F) := by
    rw [hDerivative]
    ring
  rw [← series_eq_iff_coefficients a b F (exponential_constant (-L) hNeg)]
  rw [← hMul, ← hInv]
  constructor
  · intro h
    exact (congrArg (fun P => P * F) h).symm
  · intro h
    have h' := congrArg (fun P => P * exponential L) h.symm
    simpa only [mul_assoc, hRev, mul_one] using h'
