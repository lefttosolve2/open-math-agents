import OMAStatements.S_arxiv_2112_11672

namespace OMA.X_arxiv_2112_11672

open PowerSeries OMA.S_arxiv_2112_11672

private theorem exp_zero_coeff (F : PowerSeries ℂ) (hF : constantCoeff F = 0) :
    coeff 0 (exponential F) = 1 := by
  rw [exponential, coeff_subst' (HasSubst.of_constantCoeff_zero hF), finsum_eq_single _ 0]
  · simp
  · intro n hn
    simp [coeff_zero_eq_constantCoeff_apply, hF, zero_pow hn]

private theorem exp_deriv (F : PowerSeries ℂ) (hF : constantCoeff F = 0) :
    derivative ℂ (exponential F) = exponential F * derivative ℂ F := by
  unfold exponential
  rw [derivative_subst (HasSubst.of_constantCoeff_zero hF), derivative_exp]

end OMA.X_arxiv_2112_11672

open PowerSeries OMA.S_arxiv_2112_11672 OMA.X_arxiv_2112_11672 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11672.main := by
  intro a b L hL
  let A := exponential L
  let Y := exponential (-L)
  let R : PowerSeries ℂ := 1 + C a * X - C b * X ^ 2 * derivative ℂ L
  let S : PowerSeries ℂ := Y + C a * (Y * X) + C b * (derivative ℂ Y * X ^ 2)
  have hneg : constantCoeff (-L) = 0 := by simp [hL]
  have hA₀ : coeff 0 A = 1 := exp_zero_coeff L hL
  have hY₀ : coeff 0 Y = 1 := exp_zero_coeff (-L) hneg
  have hA' : derivative ℂ A = A * derivative ℂ L := exp_deriv L hL
  have hY' : derivative ℂ Y = -(Y * derivative ℂ L) := by
    simpa using exp_deriv (-L) hneg
  have hD : derivative ℂ (A * Y) = 0 := by
    rw [Derivation.leibniz, hA', hY']
    simp only [smul_eq_mul]
    ring
  have hAY : A * Y = 1 := by
    ext n
    cases n with
    | zero =>
      change coeff 0 (A * Y) = coeff 0 (1 : PowerSeries ℂ)
      simp only [coeff_zero_eq_constantCoeff_apply] at hA₀ hY₀ ⊢
      simp [hA₀, hY₀]
    | succ n =>
      have hh := congrArg (coeff n) hD
      rw [coeff_derivative, map_zero] at hh
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hzero := (mul_eq_zero.mp hh).resolve_right hn
      simpa [coeff_one] using hzero
  have hS : S = R * Y := by
    dsimp [S, R]
    rw [hY']
    ring
  have hS₀ : coeff 0 S = 1 := by
    have hYconst : constantCoeff Y = 1 := by simpa only [coeff_zero_eq_constantCoeff_apply] using hY₀
    simp [S, coeff_zero_eq_constantCoeff_apply, hYconst]
  have hrec (n : ℕ) : coeff (n + 1) S =
      coeff (n + 1) Y + (a + b * (n : ℂ)) * coeff n Y := by
    simp only [S, map_add, coeff_C_mul, coeff_succ_mul_X]
    cases n with
    | zero => simp [coeff_mul_X_pow']
    | succ n =>
      rw [show n + 1 + 1 = n + 2 by omega, coeff_mul_X_pow, coeff_derivative]
      push_cast
      ring
  change A = R ↔ _
  constructor
  · intro h
    have heq : S = 1 := hS.trans (h ▸ hAY)
    intro n
    induction n with
    | zero => simpa using hY₀
    | succ n ih =>
      have h := congrArg (coeff (n + 1)) heq
      rw [hrec, coeff_one, if_neg (Nat.succ_ne_zero _)] at h
      rw [pow_succ, Finset.prod_range_succ]
      rw [ih] at h
      linear_combination h
  · intro h
    have h1 : S = 1 := by
      ext n
      cases n with
      | zero => simpa [coeff_one] using hS₀
      | succ n =>
        rw [hrec, h (n + 1), h n, coeff_one, if_neg (Nat.succ_ne_zero _)]
        rw [pow_succ, Finset.prod_range_succ]
        ring
    have hRY : R * Y = 1 := hS.symm.trans h1
    calc
      A = (R * Y) * A := by rw [hRY, one_mul]
      _ = R * (A * Y) := by rw [mul_assoc, mul_comm Y A]
      _ = R := by rw [hAY, mul_one]
