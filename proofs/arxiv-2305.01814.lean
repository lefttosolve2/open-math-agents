import OMAStatements.S_arxiv_2305_01814

open MvPolynomial OMA.S_arxiv_2305_01814

private lemma poisson_add (H u v : P) :
    poisson H (u + v) = poisson H u + poisson H v := by
  simp only [poisson, map_add, mul_add]
  ring

private lemma poisson_C_mul (H u : P) (c : ℝ) :
    poisson H (C c * u) = C c * poisson H u := by
  simp only [poisson, Derivation.leibniz, pderiv_C]
  ring

private lemma poisson_term (s : ℝ) (k i j : ℕ) (hk : 2 ≤ k) :
    poisson (ξ ^ 2 + C s * x ^ k)
      (C ((2 * ((i : ℝ) + 1))⁻¹) * (x ^ (i + 1) * ξ ^ (2 * j + 1))) =
    x ^ i * ξ ^ (2 * (j + 1)) -
      C (reductionFactor s k i j) * (x ^ (i + k) * ξ ^ (2 * j)) := by
  have hi : (i : ℝ) + 1 ≠ 0 := by positivity
  have hpHx : pderiv false (ξ ^ 2 + C s * x ^ k) =
      C s * C (k : ℝ) * x ^ (k - 1) := by
    simp [ξ, x, pderiv_X]
    ring
  have hpHξ : pderiv true (ξ ^ 2 + C s * x ^ k) = C 2 * ξ := by
    simp [ξ, x, pderiv_X, map_ofNat]
  have hpux : pderiv false (C ((2 * ((i : ℝ) + 1))⁻¹) * (x ^ (i + 1) * ξ ^ (2 * j + 1))) =
      C ((2 * ((i : ℝ) + 1))⁻¹) * C ((i : ℝ) + 1) * x ^ i * ξ ^ (2 * j + 1) := by
    simp [ξ, x, pderiv_X]
    ring
  have hpuξ : pderiv true (C ((2 * ((i : ℝ) + 1))⁻¹) * (x ^ (i + 1) * ξ ^ (2 * j + 1))) =
      C ((2 * ((i : ℝ) + 1))⁻¹) * C (2 * (j : ℝ) + 1) * x ^ (i + 1) * ξ ^ (2 * j) := by
    simp [ξ, x, pderiv_X, map_ofNat]
    ring
  rw [poisson, hpHx, hpHξ, hpux, hpuξ]
  have hc1 : C (2 : ℝ) * ξ * (C ((2 * ((i : ℝ) + 1))⁻¹) * C ((i : ℝ) + 1) * x ^ i *
      ξ ^ (2 * j + 1)) = x ^ i * ξ ^ (2 * (j + 1)) := by
    have hcoeff : (2 : ℝ) * ((2 * ((i : ℝ) + 1))⁻¹ * ((i : ℝ) + 1)) = 1 := by
      field_simp
    calc C (2 : ℝ) * ξ * (C ((2 * ((i : ℝ) + 1))⁻¹) * C ((i : ℝ) + 1) * x ^ i *
          ξ ^ (2 * j + 1))
        = C ((2 : ℝ) * ((2 * ((i : ℝ) + 1))⁻¹ * ((i : ℝ) + 1))) *
            (x ^ i * ξ ^ (2 * (j + 1))) := by
          simp only [map_mul]
          ring_nf
      _ = x ^ i * ξ ^ (2 * (j + 1)) := by rw [hcoeff, map_one, one_mul]
  have hc2 : C s * C (k : ℝ) * x ^ (k - 1) *
      (C ((2 * ((i : ℝ) + 1))⁻¹) * C (2 * (j : ℝ) + 1) * x ^ (i + 1) * ξ ^ (2 * j)) =
      C (reductionFactor s k i j) * (x ^ (i + k) * ξ ^ (2 * j)) := by
    have hpow : x ^ (k - 1) * x ^ (i + 1) = x ^ (i + k) := by
      rw [← pow_add, show k - 1 + (i + 1) = i + k by omega]
    have hcoeff : reductionFactor s k i j =
        s * (k : ℝ) * ((2 * ((i : ℝ) + 1))⁻¹ * (2 * (j : ℝ) + 1)) := by
      simp only [reductionFactor]
      ring
    calc C s * C (k : ℝ) * x ^ (k - 1) *
          (C ((2 * ((i : ℝ) + 1))⁻¹) * C (2 * (j : ℝ) + 1) * x ^ (i + 1) * ξ ^ (2 * j))
        = C (s * (k : ℝ) * ((2 * ((i : ℝ) + 1))⁻¹ * (2 * (j : ℝ) + 1))) *
            (x ^ (k - 1) * x ^ (i + 1) * ξ ^ (2 * j)) := by
          simp only [map_mul]
          ring
      _ = C (reductionFactor s k i j) * (x ^ (i + k) * ξ ^ (2 * j)) := by
          rw [← hcoeff, hpow]
  rw [hc1, hc2]

private lemma main_succ (s : ℝ) (k : ℕ) (hk : 2 ≤ k) (j : ℕ) :
    ∀ i : ℕ,
      poisson (ξ ^ 2 + C s * x ^ k) (reductionPolynomial s k (j + 1) i) =
        x ^ i * ξ ^ (2 * (j + 1)) -
          C (∏ p ∈ Finset.range (j + 1), reductionFactor s k (i + p * k) (j - p)) *
            x ^ (i + k * (j + 1)) := by
  induction j with
  | zero =>
    intro i
    simp only [reductionPolynomial, mul_zero, add_zero]
    rw [show (0 + 1 : ℕ) = 2 * 0 + 1 from rfl, poisson_term s k i 0 hk]
    simp
  | succ j ih =>
    intro i
    rw [reductionPolynomial, poisson_add]
    conv_lhs => arg 2; rw [poisson_C_mul]
    rw [poisson_term s k i (j + 1) hk, ih (i + k)]
    have hpow : x ^ (i + k + k * (j + 1)) = x ^ (i + k * (j + 2)) := by
      congr 1
      ring
    have hprod : ∏ p ∈ Finset.range (j + 2), reductionFactor s k (i + p * k) (j + 1 - p) =
        reductionFactor s k i (j + 1) *
          ∏ p ∈ Finset.range (j + 1), reductionFactor s k (i + k + p * k) (j - p) := by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun p _ => ?_
        congr 1
        · ring
        · omega
    simp_rw [mul_sub, ← mul_assoc, ← map_mul, hpow, hprod]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_01814.main := by
  intro s k i j _ hk hj
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
  simpa using main_succ s k hk j' i
