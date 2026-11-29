import OMAStatements.S_oeis_a104007

-- Problem: A104007
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original): with B = bernoulliPowerSeries (B (e^x - 1) = x), rescaling by -2 gives
-- u^{-1} = (1/2) B(-2x). Differentiating B (e^x - 1) = x and multiplying by B gives
-- B^2 = B - x B - x B', so for odd n >= 3 (B_n = 0) the coefficient of x^n in B^2 is
-- -B_{n-1}/(n-1)!. Hence [x^(2k+1)] u^{-2} = 2^(2k-1) B_{2k}/(2k)!, which is
-- zeta(2k)/pi^(2k) up to sign (and 1/2 vs -1/2 for k = 0); denominators agree.

open PowerSeries

namespace OMA.Oeis_a104007Proof
open OMA.S_oeis_a104007

noncomputable abbrev B : ℚ⟦X⟧ := bernoulliPowerSeries ℚ

lemma coeffB (n : ℕ) : coeff n B = bernoulli n / n.factorial := by
  simp [bernoulliPowerSeries]

lemma dexp : d⁄dX ℚ (exp ℚ) = exp ℚ := by
  ext n
  rw [coeff_derivative, coeff_exp, coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [Nat.factorial_succ]; push_cast
  field_simp

lemma Bsq : B ^ 2 = B - X * B - X * d⁄dX ℚ B := by
  have h0 : B * (exp ℚ - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h1 := congrArg (d⁄dX ℚ) h0
  rw [Derivation.leibniz, map_sub, dexp, Derivation.map_one_eq_zero, derivative_X] at h1
  simp only [smul_eq_mul, sub_zero] at h1
  have h2 : (exp ℚ - 1) * d⁄dX ℚ B + B * exp ℚ = 1 := by
    linear_combination h1
  linear_combination B * h2 - (d⁄dX ℚ B + B) * h0

lemma coeffBsq_odd (k : ℕ) (hk : 1 ≤ k) :
    coeff (2 * k + 1) (B ^ 2) = - (bernoulli (2 * k) / (2 * k).factorial) := by
  rw [Bsq, map_sub, map_sub, show 2 * k + 1 = (2 * k) + 1 from rfl, coeff_succ_X_mul,
    coeff_succ_X_mul, coeff_derivative]
  simp only [coeffB]
  rw [bernoulli_eq_zero_of_odd (by exact odd_two_mul_add_one k) (by omega)]
  simp

lemma coeffBsq_one : coeff 1 (B ^ 2) = -1 := by
  rw [Bsq, map_sub, map_sub, show (1:ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
    coeff_succ_X_mul, coeff_derivative]
  simp only [coeffB]
  simp [bernoulli_one]


lemma Xu : X * u = 1 - rescale (-2 : ℚ) (exp ℚ) := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_X_mul, map_sub, coeff_rescale, coeff_exp]; simp
  · rw [coeff_succ_X_mul, map_sub, coeff_rescale, coeff_exp]
    simp [u, div_eq_mul_inv]

lemma Ru : rescale (-2 : ℚ) B * u = C (2 : ℚ) := by
  have h0 : B * (exp ℚ - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h1 := congrArg (rescale (-2 : ℚ)) h0
  rw [map_mul, map_sub, map_one, rescale_X] at h1
  have h2 : X * (rescale (-2 : ℚ) B * u) = X * C (2 : ℚ) := by
    have : X * (rescale (-2 : ℚ) B * u) = rescale (-2 : ℚ) B * (X * u) := by ring
    rw [this, Xu, show (C (2:ℚ)) = - C (-2 : ℚ) by simp [map_neg]]
    linear_combination (-1 : ℚ⟦X⟧) * h1
  ext n
  have := congrArg (coeff (n + 1)) h2
  rwa [coeff_succ_X_mul, coeff_succ_X_mul] at this

lemma uinv : u⁻¹ = C (1 / 2 : ℚ) * rescale (-2 : ℚ) B := by
  have hu : constantCoeff u ≠ 0 := by
    simp [u]
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one hu]
  rw [mul_assoc, Ru, ← map_mul]; norm_num

lemma coeff_main (n : ℕ) :
    coeff n (u⁻¹ ^ 2) = (1 / 4 : ℚ) * (-2) ^ n * coeff n (B ^ 2) := by
  rw [uinv, mul_pow, ← map_pow, ← map_pow, coeff_C_mul, coeff_rescale]
  ring


lemma den_sign (q : ℚ) (k : ℕ) : ((-1 : ℚ) ^ k * q).den = q.den := by
  rcases neg_one_pow_eq_or ℚ k with h | h <;> simp [h, Rat.neg_den]

theorem final : ∀ n : ℕ, a (2 * n + 1) = A002432 n := by
  intro n
  unfold a A002432
  rcases n with _ | j
  · rw [coeff_main, show 2 * 0 + 1 = 1 from rfl, coeffBsq_one]
    simp only [zetaRatio, if_true]
    rw [show ((1/4 : ℚ) * (-2) ^ 1 * -1) = -(-1/2) by norm_num, Rat.neg_den]
  · rw [coeff_main, coeffBsq_odd (j + 1) (by omega)]
    have hz : zetaRatio (j + 1) = (-1 : ℚ) ^ j *
        ((1 / 4 : ℚ) * (-2) ^ (2 * (j + 1) + 1) * -(bernoulli (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℚ))) := by
      unfold zetaRatio
      rw [if_neg (by omega), show j + 1 - 1 = j from rfl, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
      have hp : (-2 : ℚ) ^ (2 * (j + 1) + 1) = -(4 * 2 ^ (2 * j + 1)) := by
        rw [Odd.neg_pow ⟨j + 1, by ring⟩]; ring
      rw [hp]
      ring
    rw [hz, den_sign]

end OMA.Oeis_a104007Proof

open OMA.Oeis_a104007Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a104007.main := final
