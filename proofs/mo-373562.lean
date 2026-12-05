import OMAStatements.S_mo_373562
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373562.main := by
  intro δ hδ
  have h2 : Real.log (riemannZeta ((1 + δ : ℝ) : ℂ)).re =
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1 + δ) * Real.log n) :=
    log_riemannZeta_eq (by linarith)
  refine ⟨?_, h2.symm⟩
  set f : ℕ → ℝ := OMA.S_mo_373562.coefficient with hfdef
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n
    simp only [hfdef, OMA.S_mo_373562.coefficient]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n))
  have hfle : ∀ n : ℕ, f n ≤ (n : ℝ)⁻¹ := by
    intro n
    simp only [hfdef, OMA.S_mo_373562.coefficient]
    rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
    · rw [← h, mul_zero, div_zero]; positivity
    · have hn : (0 : ℝ) < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at h
        · exact_mod_cast hn
      rw [div_le_iff₀ (mul_pos hn h)]
      calc ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
            ArithmeticFunction.vonMangoldt_le_log
        _ = (n : ℝ)⁻¹ * (n * Real.log n) := by field_simp
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, f k ≤ 1 + Real.log n := by
    intro n
    calc ∑ k ∈ Finset.Icc 1 n, f k ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ :=
          Finset.sum_le_sum fun k _ => hfle k
      _ = (harmonic n : ℝ) := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ 1 + Real.log n := harmonic_le_one_add_log n
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ (δ / 2) := by
    refine Asymptotics.IsBigO.of_bound (1 + 2 / δ) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := Real.one_le_rpow hn1 (by positivity)
    have h3 : Real.log n ≤ (n : ℝ) ^ (δ / 2) / (δ / 2) :=
      Real.log_le_rpow_div (by positivity) (by positivity)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => hf0 k),
      Real.norm_of_nonneg (by positivity)]
    calc ∑ k ∈ Finset.Icc 1 n, f k ≤ 1 + Real.log n := hsum n
      _ ≤ (n : ℝ) ^ (δ / 2) + (n : ℝ) ^ (δ / 2) / (δ / 2) := add_le_add h1 h3
      _ = (1 + 2 / δ) * (n : ℝ) ^ (δ / 2) := by field_simp
  have key := LSeries_eq_mul_integral_of_nonneg f (r := δ / 2) (by positivity) (s := (δ : ℂ))
    (by simp; linarith) hO hf0
  have hf00 : (fun n : ℕ => (f n : ℂ)) 0 = 0 := by
    simp [hfdef, OMA.S_mo_373562.coefficient]
  rw [LSeries_def₀ hf00] at key
  have hL : ∑' n : ℕ, (f n : ℂ) / (n : ℂ) ^ (δ : ℂ) =
      ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n /
        ((n : ℝ) ^ (1 + δ) * Real.log n) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hz : f 0 = 0 := by simp [hfdef, OMA.S_mo_373562.coefficient]
      simp [hz]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have e1 : ((n : ℝ) ^ (1 + δ)) = n * (n : ℝ) ^ δ := by
        rw [Real.rpow_add hn', Real.rpow_one]
      have e2 : ((n : ℂ) ^ (δ : ℂ)) = (((n : ℝ) ^ δ : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hn'.le]; simp
      rw [e2, ← Complex.ofReal_div]
      congr 1
      simp only [hfdef, OMA.S_mo_373562.coefficient]
      rw [e1, div_div]
      congr 1
      ring
  have hR : ∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (f k : ℂ)) * (t : ℂ) ^ (-((δ : ℂ) + 1)) =
      ((∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-(δ + 1)) : ℝ) : ℂ) := by
    have h := integral_ofReal (𝕜 := ℂ)
      (μ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)))
      (f := fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-(δ + 1)))
    refine Eq.trans ?_ h
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) ≤ t := le_trans zero_le_one (le_of_lt ht)
    have e : ((t ^ (-(δ + 1)) : ℝ) : ℂ) = (t : ℂ) ^ (-((δ : ℂ) + 1)) := by
      rw [Complex.ofReal_cpow ht0]; simp
    show _ = (((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-(δ + 1)) : ℝ) : ℂ)
    rw [Complex.ofReal_mul, e, Complex.ofReal_sum]
  rw [hL, hR, ← Complex.ofReal_mul] at key
  exact (Complex.ofReal_injective key).symm
