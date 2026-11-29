import OMAStatements.S_mo_442379
import Mathlib

-- Problem mo-442379: E_{2n} = ∑_{k=1}^{n} (-1)^k / 2^{k-1} ∑_{m<k} (-1)^m C(2k, m) (k - m)^{2n}.
-- Upstream: statements/mo-442379.lean (declaration OMA.S_mo_442379.main)
--
-- Proof (the asker's own answer): with u = cosh x - 1 = 2 sinh²(x/2) = (e^{x/2} - e^{-x/2})²/2,
-- sech = 1/(1 + u) and u has order 2, so [x^{2n}] sech = ∑_{k ≤ n} (-1)^k [x^{2n}] u^k (geometric
-- sum; the remainder u^{n+1}/(1+u) has order ≥ 2n + 2). Expanding u^k by the binomial theorem gives
-- 2^{-k} ∑_{j ≤ 2k} (-1)^j C(2k, j) (j - k)^{2n} / (2n)!, and folding j ↦ 2k - j (the j = k term
-- vanishes for n ≥ 1) turns the inner sum into 2 ∑_{m < k} (-1)^m C(2k, m) (k - m)^{2n}.

open PowerSeries OMA.S_mo_442379

namespace MO442379

lemma coeff_e (t : ℚ) (m : ℕ) : coeff m (rescale t (exp ℚ)) = t ^ m / m.factorial := by
  rw [coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

lemma e_pow (t : ℚ) (j : ℕ) : (rescale t (exp ℚ)) ^ j = rescale ((j : ℚ) * t) (exp ℚ) := by
  induction j with
  | zero => simp [rescale_zero, constantCoeff_exp]
  | succ j ih =>
    rw [pow_succ, ih, exp_mul_exp_eq_exp_add]
    congr 1
    push_cast; ring

lemma e_zero : rescale (0 : ℚ) (exp ℚ) = 1 := by simp [rescale_zero, constantCoeff_exp]

lemma u_eq : coshS - 1 =
    C (1 / 2 : ℚ) * (rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ)) ^ 2 := by
  have h1 : rescale (1 / 2 : ℚ) (exp ℚ) * rescale (1 / 2 : ℚ) (exp ℚ) = exp ℚ := by
    rw [exp_mul_exp_eq_exp_add]; norm_num
  have h2 : rescale (1 / 2 : ℚ) (exp ℚ) * rescale (-1 / 2 : ℚ) (exp ℚ) = 1 := by
    rw [exp_mul_exp_eq_exp_add]; norm_num [e_zero]
  have h3 : rescale (-1 / 2 : ℚ) (exp ℚ) * rescale (-1 / 2 : ℚ) (exp ℚ) =
      rescale (-1 : ℚ) (exp ℚ) := by
    rw [exp_mul_exp_eq_exp_add]; norm_num
  have h4 : C (1 / 2 : ℚ) * 2 = 1 := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm, ← map_mul]; norm_num
  unfold coshS
  linear_combination (-C (1 / 2 : ℚ)) * h1 + (2 * C (1 / 2 : ℚ)) * h2 + (-C (1 / 2 : ℚ)) * h3 + h4

lemma coeff_u_pow (k n : ℕ) : coeff (2 * n) ((coshS - 1) ^ k) =
    (1 / 2 : ℚ) ^ k * ∑ j ∈ Finset.range (2 * k + 1),
      (-1 : ℚ) ^ (2 * k - j) * ((2 * k).choose j : ℚ) * ((j : ℚ) - k) ^ (2 * n) /
        (2 * n).factorial := by
  rw [u_eq, mul_pow, ← pow_mul, sub_eq_add_neg, add_pow, ← map_pow, coeff_C_mul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ 2 * k := by simp at hj; omega
  have key : rescale (1 / 2 : ℚ) (exp ℚ) ^ j * (-rescale (-1 / 2 : ℚ) (exp ℚ)) ^ (2 * k - j) *
      ((2 * k).choose j : ℚ⟦X⟧) =
      C ((-1 : ℚ) ^ (2 * k - j) * ((2 * k).choose j : ℚ)) * rescale ((j : ℚ) - k) (exp ℚ) := by
    rw [neg_pow, e_pow, e_pow]
    have hc : ((-1 : ℚ⟦X⟧)) ^ (2 * k - j) = C ((-1 : ℚ) ^ (2 * k - j)) := by simp
    have hn : ((2 * k).choose j : ℚ⟦X⟧) = C ((2 * k).choose j : ℚ) := by simp
    have he : rescale ((j : ℚ) * (1 / 2)) (exp ℚ) *
        rescale (((2 * k - j : ℕ) : ℚ) * (-1 / 2)) (exp ℚ) = rescale ((j : ℚ) - k) (exp ℚ) := by
      rw [exp_mul_exp_eq_exp_add]
      congr 1
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc, hn, map_mul, ← he]
    ring
  rw [key, coeff_C_mul, coeff_e]
  ring

lemma inner (K n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (2 * K + 1), (-1 : ℚ) ^ (2 * K - j) * ((2 * K).choose j : ℚ) *
        ((j : ℚ) - K) ^ (2 * n) =
      2 * ∑ m ∈ Finset.range K, (-1 : ℚ) ^ m * ((2 * K).choose m : ℚ) *
        ((K - m : ℕ) : ℚ) ^ (2 * n) := by
  set f : ℕ → ℚ := fun j => (-1 : ℚ) ^ (2 * K - j) * ((2 * K).choose j : ℚ) *
    ((j : ℚ) - K) ^ (2 * n) with hf
  have hsym : ∀ j ≤ 2 * K, f (2 * K - j) = f j := by
    intro j hj
    simp only [hf]
    rw [Nat.choose_symm hj, show 2 * K - (2 * K - j) = j by omega,
      neg_one_pow_eq_pow_mod_two (n := j), neg_one_pow_eq_pow_mod_two (n := 2 * K - j),
      show (2 * K - j) % 2 = j % 2 by omega, Nat.cast_sub hj]
    congr 1
    rw [show ((2 * K : ℕ) : ℚ) - j - K = -((j : ℚ) - K) by push_cast; ring, pow_mul, pow_mul,
      neg_sq]
  have hmid : f K = 0 := by
    simp only [hf, sub_self]
    rw [zero_pow (by omega), mul_zero]
  have hterm : ∀ m < K, f m = (-1 : ℚ) ^ m * ((2 * K).choose m : ℚ) * ((K - m : ℕ) : ℚ) ^ (2 * n) := by
    intro m hm
    simp only [hf]
    rw [neg_one_pow_eq_pow_mod_two (n := m), neg_one_pow_eq_pow_mod_two (n := 2 * K - m),
      show (2 * K - m) % 2 = m % 2 by omega, Nat.cast_sub hm.le,
      show (m : ℚ) - K = -((K : ℚ) - m) by ring, pow_mul, pow_mul, neg_sq]
  show ∑ j ∈ Finset.range (2 * K + 1), f j = _
  rw [show 2 * K + 1 = K + (K + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ',
    add_zero, hmid, add_zero]
  have hrefl : ∑ x ∈ Finset.range K, f (K + (x + 1)) = ∑ m ∈ Finset.range K, f m := by
    rw [← Finset.sum_range_reflect f K]
    apply Finset.sum_congr rfl
    intro x hx
    simp at hx
    rw [← hsym (K - 1 - x) (by omega), show 2 * K - (K - 1 - x) = K + (x + 1) by omega]
  rw [hrefl, ← two_mul]
  congr 1
  exact Finset.sum_congr rfl fun m hm => hterm m (by simpa using hm)

end MO442379

open MO442379 in
theorem OMA.solution : type_of% @OMA.S_mo_442379.main := by
  intro n hn
  have hc0 : coeff 0 coshS = 1 := by
    simp only [coshS, coeff_C_mul, map_add, coeff_e, coeff_exp]; norm_num
  have hc1 : coeff 1 coshS = 0 := by
    simp only [coshS, coeff_C_mul, map_add, coeff_e, coeff_exp]; norm_num
  have hcc : constantCoeff coshS ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hc0]; norm_num
  have hSmul : coshS⁻¹ * coshS = 1 := PowerSeries.inv_mul_cancel _ hcc
  set u := coshS - 1 with hu
  have geom : (1 + u) * ∑ k ∈ Finset.range (n + 1), (-u) ^ k = 1 - (-u) ^ (n + 1) := by
    have := mul_neg_geom_sum (-u) (n + 1); rwa [sub_neg_eq_add] at this
  have hsum : ∑ k ∈ Finset.range (n + 1), (-u) ^ k = coshS⁻¹ - coshS⁻¹ * (-u) ^ (n + 1) := by
    calc ∑ k ∈ Finset.range (n + 1), (-u) ^ k
        = coshS⁻¹ * coshS * ∑ k ∈ Finset.range (n + 1), (-u) ^ k := by rw [hSmul, one_mul]
      _ = coshS⁻¹ * ((1 + u) * ∑ k ∈ Finset.range (n + 1), (-u) ^ k) := by rw [hu]; ring
      _ = coshS⁻¹ * (1 - (-u) ^ (n + 1)) := by rw [geom]
      _ = _ := by ring
  have hdiv : X ^ 2 ∣ -u := by
    rw [dvd_neg]
    refine X_pow_dvd_iff.mpr fun m hm => ?_
    interval_cases m
    · simp only [hu, map_sub, hc0, coeff_one]; norm_num
    · simp only [hu, map_sub, hc1, coeff_one]; norm_num
  have hvanish : coeff (2 * n) (coshS⁻¹ * (-u) ^ (n + 1)) = 0 := by
    have hd : X ^ (2 * (n + 1)) ∣ coshS⁻¹ * (-u) ^ (n + 1) := by
      rw [pow_mul]; exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hdiv _) _
    exact X_pow_dvd_iff.mp hd _ (by omega)
  have hS : coeff (2 * n) coshS⁻¹ =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * coeff (2 * n) (u ^ k) := by
    have h := congrArg (coeff (2 * n)) hsum
    rw [map_sub, hvanish, sub_zero, map_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow, show ((-1 : ℚ⟦X⟧)) ^ k = C ((-1 : ℚ) ^ k) by simp, coeff_C_mul]
  rw [hS, Finset.mul_sum, Finset.sum_range_succ', show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by
    ext; simp,
    Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
  have hk0 : ((2 * n).factorial : ℚ) * ((-1 : ℚ) ^ 0 * coeff (2 * n) (u ^ 0)) = 0 := by
    rw [pow_zero, pow_zero, coeff_one, if_neg (by omega)]; ring
  rw [hk0, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfac : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  rw [hu, coeff_u_pow, ← Finset.sum_div, show 1 + k = k + 1 by ring, inner (k + 1) n hn,
    show k + 1 - 1 = k by omega]
  simp only [one_div, inv_pow]
  field_simp
  ring

