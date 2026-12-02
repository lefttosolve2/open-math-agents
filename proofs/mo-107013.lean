import OMAStatements.S_mo_107013
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Polynomial Filter MeasureTheory
open scoped BigOperators Topology
open OMA.S_mo_107013

private theorem endpoint_nonzero (p : ℕ → ℝ → ℝ) (edge : ℝ)
    (hSigns : ∀ n, p n edge * p (n + 1) edge < 0) (n : ℕ) : p n edge ≠ 0 := by
  intro h
  have hs := hSigns n
  rw [h, zero_mul] at hs
  exact lt_irrefl _ hs

private theorem ratio_neg {u v : ℝ} (h : u * v < 0) : v / u < 0 := by
  have hu : u ≠ 0 := by
    intro hu
    simp [hu] at h
  have hEq : v / u = (u * v) / u ^ 2 := by
    field_simp
  rw [hEq]
  exact div_neg_of_neg_of_pos h (sq_pos_of_ne_zero hu)

private theorem endpoint_rates_pos (a : ℕ → ℝ) (p : ℕ → ℝ → ℝ) (edge : ℝ)
    (ha : ∀ n, 0 < a n) (hSigns : ∀ n, p n edge * p (n + 1) edge < 0) :
    endpointDeath a p edge 0 = 0 ∧ (∀ n, 0 < endpointBirth a p edge n) ∧
      (∀ n, 0 < endpointDeath a p edge (n + 1)) := by
  refine ⟨by simp [endpointDeath, lowerCoeff], ?_, ?_⟩
  · intro n
    unfold endpointBirth
    rw [mul_div_assoc]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (ha n)) (ratio_neg (hSigns n))
  · intro n
    unfold endpointDeath lowerCoeff
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [mul_div_assoc]
    have hs : p (n + 1) edge * p n edge < 0 := by rw [mul_comm]; exact hSigns n
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (ha n)) (ratio_neg hs)

private theorem endpoint_diagonal (a diagonal : ℕ → ℝ) (p : ℕ → ℝ → ℝ) (edge : ℝ)
    (hRec : JacobiRecurrence a diagonal p) (hSigns : ∀ n, p n edge * p (n + 1) edge < 0)
    (n : ℕ) :
    endpointBirth a p edge n + endpointDeath a p edge n = diagonal n - edge := by
  have hp := endpoint_nonzero p edge hSigns n
  have h := hRec n edge
  unfold endpointBirth endpointDeath
  field_simp
  linarith

private theorem endpoint_harmonic (a diagonal : ℕ → ℝ) (p : ℕ → ℝ → ℝ) (edge : ℝ)
    (hRec : JacobiRecurrence a diagonal p) (hSigns : ∀ n, p n edge * p (n + 1) edge < 0) :
    BirthDeathRecurrence (endpointBirth a p edge) (endpointDeath a p edge) (endpointNormalized p edge) := by
  intro n x
  have hp := endpoint_nonzero p edge hSigns
  rw [endpoint_diagonal a diagonal p edge hRec hSigns n]
  unfold endpointBirth endpointDeath endpointNormalized
  have h := hRec n (edge + x)
  field_simp [hp]
  linear_combination h

private theorem endpoint_balance (a : ℕ → ℝ) (p : ℕ → ℝ → ℝ) (edge : ℝ)
    (hSigns : ∀ n, p n edge * p (n + 1) edge < 0) (n : ℕ) :
    endpointWeight p edge n * endpointBirth a p edge n =
      endpointWeight p edge (n + 1) * endpointDeath a p edge (n + 1) := by
  have hp := endpoint_nonzero p edge hSigns
  simp [endpointWeight, endpointBirth, endpointDeath, lowerCoeff, div_pow]
  field_simp [hp]

private theorem no_unbounded_off_diagonal_product (birth death : ℕ → ℝ) (b c : ℝ)
    (hc : 0 < c) (hRates : ∀ n, 0 ≤ birth n ∧ 0 ≤ death n ∧ birth n + death n = b)
    (hProduct : ∀ n, birth n * death (n + 1) = c * ((n : ℝ) + 1)) : False := by
  have hb : 0 ≤ b := by linarith [(hRates 0).1, (hRates 0).2.1, (hRates 0).2.2]
  have hBound (n : ℕ) : birth n * death (n + 1) ≤ b ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (by linarith [(hRates n).2.1, (hRates n).2.2])
      (by linarith [(hRates (n + 1)).1, (hRates (n + 1)).2.2]) (hRates (n + 1)).2.1 hb
  obtain ⟨n, hn⟩ := exists_nat_gt (b ^ 2 / c)
  have hgt := (div_lt_iff₀ hc).1 hn
  have hnBound := hBound n
  rw [hProduct] at hnBound
  nlinarith

private theorem hermite_affine_coefficients_impossible (basisScale : ℕ → ℝ) (stretch diagonal c : ℝ)
    (hScale : ∀ n, basisScale n ≠ 0) (hStretch : stretch ≠ 0) (hc : 0 < c) :
    ¬ ∃ (birth death : ℕ → ℝ),
      (∀ n, 0 ≤ birth n ∧ 0 ≤ death n ∧ birth n + death n = diagonal) ∧
      (∀ n, -birth n = basisScale n / (stretch * basisScale (n + 1))) ∧
      (∀ n, -death (n + 1) =
        c * ((n : ℝ) + 1) * basisScale (n + 1) / (stretch * basisScale n)) := by
  rintro ⟨birth, death, hRates, hB, hD⟩
  apply no_unbounded_off_diagonal_product birth death diagonal (c / stretch ^ 2)
    (div_pos hc (sq_pos_of_ne_zero hStretch)) hRates
  intro n
  calc
    birth n * death (n + 1) = (-birth n) * (-death (n + 1)) := by ring
    _ = (c / stretch ^ 2) * ((n : ℝ) + 1) := by
      rw [hB, hD]
      field_simp [hScale, hStretch]

private theorem shifted_coeff (n k : ℕ) :
    (shifted n).coeff k = (-1 : ℝ) ^ k * coefficientMagnitude n k := by
  rw [shifted, Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre, coefficientMagnitude, Nat.choose_symm_add]
  change ((↑((-1 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ))) : ℝ) = _
  push_cast
  ring

private theorem magnitude_zero {n k : ℕ} (h : n < k) : coefficientMagnitude n k = 0 := by
  simp [coefficientMagnitude, Nat.choose_eq_zero_of_lt h]

private theorem magnitude_origin (n : ℕ) : coefficientMagnitude n 0 = 1 := by
  simp [coefficientMagnitude]

private theorem magnitude_raise_degree (n k : ℕ) (hk : k ≤ n + 1) :
    ((n : ℝ) + 1 - k) * coefficientMagnitude (n + 1) k =
      ((n : ℝ) + k + 1) * coefficientMagnitude n k := by
  have h1Nat := Nat.choose_mul_succ_eq n k
  have h1 := congrArg (fun z : ℕ => (z : ℝ)) h1Nat
  push_cast [Nat.cast_sub hk] at h1
  have h2Nat := Nat.choose_mul_succ_eq (n + k) k
  have hs : n + k + 1 - k = n + 1 := by omega
  rw [hs, show n + k + 1 = n + 1 + k by omega] at h2Nat
  have h2 := congrArg (fun z : ℕ => (z : ℝ)) h2Nat
  push_cast at h2
  apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
  unfold coefficientMagnitude
  calc
    ((n : ℝ) + 1) * (((n : ℝ) + 1 - k) * (((n + 1).choose k : ℝ) * ((n + 1 + k).choose k : ℝ))) =
      (((n + 1).choose k : ℝ) * ((n : ℝ) + 1 - k)) * (((n + 1 + k).choose k : ℝ) * ((n : ℝ) + 1)) := by ring
    _ = ((n : ℝ) + 1) * (((n : ℝ) + k + 1) * ((n.choose k : ℝ) * ((n + k).choose k : ℝ))) := by
      rw [← h1, ← h2]
      ring

private theorem magnitude_raise_index (n k : ℕ) (hk : k ≤ n) :
    ((k : ℝ) + 1) ^ 2 * coefficientMagnitude n (k + 1) =
      ((n : ℝ) - k) * ((n : ℝ) + k + 1) * coefficientMagnitude n k := by
  have h1 := congrArg (fun z : ℕ => (z : ℝ)) (Nat.choose_succ_right_eq n k)
  push_cast [Nat.cast_sub hk] at h1
  have h2Nat := Nat.add_one_mul_choose_eq (n + k) k
  rw [show n + k + 1 = n + (k + 1) by omega] at h2Nat
  have h2 := congrArg (fun z : ℕ => (z : ℝ)) h2Nat
  push_cast at h2
  unfold coefficientMagnitude
  calc
    ((k : ℝ) + 1) ^ 2 * ((n.choose (k + 1) : ℝ) * ((n + (k + 1)).choose (k + 1) : ℝ)) =
      (n.choose (k + 1) * ((k : ℝ) + 1)) * ((n + (k + 1)).choose (k + 1) * ((k : ℝ) + 1)) := by ring
    _ = _ := by rw [h1, ← h2]; ring

private theorem magnitude_three_term (m k : ℕ) :
    ((m : ℝ) + 2) * coefficientMagnitude (m + 2) (k + 1) +
        ((m : ℝ) + 1) * coefficientMagnitude m (k + 1) =
      (2 * ((m : ℝ) + 1) + 1) * (coefficientMagnitude (m + 1) (k + 1) +
        2 * coefficientMagnitude (m + 1) k) := by
  by_cases hInner : k + 1 ≤ m + 1
  · have hUp := magnitude_raise_degree (m + 1) (k + 1) (by omega)
    have hDown := magnitude_raise_degree m (k + 1) hInner
    have hRight := magnitude_raise_index (m + 1) k (by omega)
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
    have hA : (m : ℝ) + 1 - k ≠ 0 := by linarith
    have hB : (m : ℝ) + k + 2 ≠ 0 := by positivity
    have eUp :
        coefficientMagnitude (m + 2) (k + 1) =
          ((m : ℝ) + k + 3) * coefficientMagnitude (m + 1) (k + 1) / ((m : ℝ) + 1 - k) := by
      apply (eq_div_iff hA).2
      push_cast at hUp
      linear_combination hUp
    have eDown :
        coefficientMagnitude m (k + 1) =
          ((m : ℝ) - k) * coefficientMagnitude (m + 1) (k + 1) / ((m : ℝ) + k + 2) := by
      apply (eq_div_iff hB).2
      push_cast at hDown
      linear_combination -hDown
    have ePrev :
        coefficientMagnitude (m + 1) k =
          ((k : ℝ) + 1) ^ 2 * coefficientMagnitude (m + 1) (k + 1) /
            (((m : ℝ) + 1 - k) * ((m : ℝ) + k + 2)) := by
      apply (eq_div_iff (mul_ne_zero hA hB)).2
      push_cast at hRight
      linear_combination -hRight
    rw [eUp, eDown, ePrev]
    field_simp
    ring
  · by_cases hEdge : k = m + 1
    · subst k
      rw [magnitude_zero (show m < m + 1 + 1 by omega),
        magnitude_zero (show m + 1 < m + 1 + 1 by omega)]
      have hUp := magnitude_raise_degree (m + 1) (m + 1) (Nat.le_succ _)
      have hRight := magnitude_raise_index (m + 2) (m + 1) (Nat.le_succ _)
      simp only [show m + 1 + 1 = m + 2 by omega]
      push_cast at hUp hRight
      have hMul : ((m : ℝ) + 2) *
          ((((m : ℝ) + 2) * coefficientMagnitude (m + 2) (m + 2)) -
            (2 * ((m : ℝ) + 1) + 1) * (2 * coefficientMagnitude (m + 1) (m + 1))) = 0 := by
        linear_combination hRight + 2 * ((m : ℝ) + 2) * hUp
      have hEq := (mul_eq_zero.mp hMul).resolve_left (show (m : ℝ) + 2 ≠ 0 by positivity)
      linarith
    · have hk : m + 2 ≤ k := by omega
      rw [magnitude_zero (show m + 2 < k + 1 by omega), magnitude_zero (show m < k + 1 by omega),
        magnitude_zero (show m + 1 < k + 1 by omega), magnitude_zero (show m + 1 < k by omega)]
      ring

private theorem shifted_three_term (m : ℕ) :
    C ((m : ℝ) + 2) * shifted (m + 2) + C ((m : ℝ) + 1) * shifted m =
    C (2 * ((m : ℝ) + 1) + 1) * (shifted (m + 1) - C 2 * (shifted (m + 1) * X)) := by
  ext j
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
  cases j with
  | zero =>
    simp only [coeff_mul_X_zero, shifted_coeff, pow_zero, magnitude_origin, one_mul]
    ring
  | succ k =>
    rw [coeff_mul_X]
    simp only [shifted_coeff, pow_succ]
    linear_combination (-((-1 : ℝ) ^ k)) * magnitude_three_term m k

private theorem shifted_zero : shifted 0 = 1 := by
  simp [shifted, Polynomial.shiftedLegendre]

private theorem shifted_one : shifted 1 = 1 - C 2 * X := by
  norm_num [shifted, Polynomial.shiftedLegendre, Finset.sum_range_succ, sub_eq_add_neg, add_comm]
  exact (Polynomial.C_ofNat (R := ℝ) 2).symm

private theorem legendre_rates (n : ℕ) :
    0 < legendreBirth n ∧ 0 ≤ legendreDeath n ∧ legendreBirth n + legendreDeath n = 1 := by
  unfold legendreBirth legendreDeath
  have h : 0 < 2 * (n : ℝ) + 1 := by positivity
  refine ⟨by positivity, by positivity, ?_⟩
  field_simp
  ring

private theorem legendre_balance (n : ℕ) :
    legendreWeight n * legendreBirth n = (n : ℝ) + 1 ∧
      legendreWeight (n + 1) * legendreDeath (n + 1) = (n : ℝ) + 1 := by
  have hc (m : ℕ) : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  unfold legendreWeight legendreBirth legendreDeath
  refine ⟨?_, ?_⟩
  · rw [mul_div_cancel₀ _ (hc n)]
  · rw [mul_div_cancel₀ _ (hc (n + 1)), Nat.cast_add, Nat.cast_one]

private theorem legendre_at_left (n : ℕ) : legendreSpectralPolynomial n 0 = 1 := by
  simp [legendreSpectralPolynomial, ← Polynomial.coeff_zero_eq_eval_zero, shifted_coeff, magnitude_origin]

private theorem legendreRec :
    BirthDeathRecurrence legendreBirth legendreDeath legendreSpectralPolynomial := by
  intro n x
  rw [(legendre_rates n).2.2]
  cases n with
  | zero =>
    simp [legendreSpectralPolynomial, legendreBirth, legendreDeath, shifted_zero, shifted_one]
    ring
  | succ m =>
    have h := congrArg (Polynomial.eval (x / 2)) (shifted_three_term m)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub] at h
    unfold legendreSpectralPolynomial legendreBirth legendreDeath
    simp only [Nat.cast_succ, Nat.succ_sub_one]
    have hd : 2 * ((m : ℝ) + 1) + 1 ≠ 0 := by positivity
    field_simp
    linear_combination h

private theorem legendre_harmonic (m : ℕ) :
    legendreBirth (m + 1) * (harmonicScale (m + 2) - harmonicScale (m + 1)) =
      legendreDeath (m + 1) * (harmonicScale (m + 1) - harmonicScale m) := by
  have h1 : harmonicScale (m + 2) - harmonicScale (m + 1) =
      1 / (((m : ℝ) + 1) + 1) := by
    rw [show m + 2 = (m + 1) + 1 by omega, harmonicScale, Nat.cast_add, Nat.cast_one]
    ring
  have h0 : harmonicScale (m + 1) - harmonicScale m = 1 / ((m : ℝ) + 1) := by
    rw [harmonicScale]
    ring
  unfold legendreBirth legendreDeath
  rw [h1, h0]
  push_cast
  field_simp

private theorem harmonic_atTop : Tendsto harmonicScale atTop atTop := by
  have h (n : ℕ) : harmonicScale n = ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
    induction n with
    | zero => simp [harmonicScale]
    | succ n ih => rw [Finset.sum_range_succ, harmonicScale, ih]
  simpa only [← h] using Real.tendsto_sum_range_one_div_nat_succ_atTop

private theorem weight_not_summable : ¬ Summable legendreWeight := by
  intro hs
  have h := hs.tendsto_atTop_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨n, hn⟩ := h.exists
  change 2 * (n : ℝ) + 1 < 1 at hn
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem return_integral_zero : legendreReturnIntegral 0 = 1 := by
  norm_num [legendreReturnIntegral, intervalIntegral.integral_const]

private theorem return_integral_positive (t : ℝ) (ht : 0 < t) :
    legendreReturnIntegral t = (1 - Real.exp (-2 * t)) / (2 * t) := by
  have hd (u : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-t * x) / (-t)) (Real.exp (-t * u)) u := by
    have ht' : HasDerivAt (fun x : ℝ => -t * x) (-t) u := by
      simpa using (hasDerivAt_id u).const_mul (-t)
    simpa only [mul_div_cancel_right₀ _ (neg_ne_zero.mpr (ne_of_gt ht))] using ht'.exp.div_const (-t)
  have hi : IntervalIntegrable (fun x : ℝ => Real.exp (-t * x)) volume 0 2 :=
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (-t * x))).intervalIntegrable _ _
  rw [legendreReturnIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi]
  simp only [mul_zero, Real.exp_zero, div_neg]
  rw [show -t * 2 = -2 * t by ring]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_107013.main := by
  refine ⟨?_, ⟨by norm_num [legendreDeath], legendre_rates⟩, legendre_balance, legendre_at_left, legendreRec, legendre_harmonic,
    harmonic_atTop, weight_not_summable, ⟨return_integral_zero, return_integral_positive⟩,
    hermite_affine_coefficients_impossible⟩
  intro a diagonal p edge hRec ha hSigns
  obtain ⟨hD₀, hB, hD⟩ := endpoint_rates_pos a p edge ha hSigns
  exact ⟨hD₀, hB, hD, endpoint_diagonal a diagonal p edge hRec hSigns,
    endpoint_harmonic a diagonal p edge hRec hSigns, endpoint_balance a p edge hSigns⟩
