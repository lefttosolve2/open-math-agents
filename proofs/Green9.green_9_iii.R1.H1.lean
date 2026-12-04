import OMAReductions.R_Green9_green_9_iii_R1
import Mathlib

-- Step Green9.green_9_iii.R1.H1: hypothesis H1 of reduction Green9.green_9_iii.R1
-- (the bridge from the integer bound `r ^ k * 5 ^ n ≤ C ^ k * (5 ^ n) ^ k` to
-- `r ≪ (5 ^ n) ^ (1 - c)`, where `≪` is Vinogradov notation for Big-O: taking
-- k-th roots gives `r ≤ C * (5 ^ n) ^ (1 - 1/k)`, and any `c < 1 / k`, e.g.
-- `c = 1 / (2k)`, works because `(5 ^ n) ^ (1 - 1/k) ≤ (5 ^ n) ^ (1 - 1/(2k))`).
-- Credit: @noneNAME114

open Filter Asymptotics

theorem OMA.solution : OMA.R_Green9_green_9_iii_R1.H1 := by
  rintro ⟨k, C, N₀, hk, hC⟩
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨1 / (2 * (k : ℝ)), by positivity, ?_⟩
  -- Pointwise bound: r n ≤ C * (5 ^ n) ^ (1 - 1 / k) for n ≥ N₀.
  have key : ∀ n : ℕ, N₀ ≤ n →
      ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 : ℝ)
        ≤ (C : ℝ) * ((5 : ℝ) ^ n) ^ (1 - 1 / (k : ℝ)) := by
    intro n hn
    have h := hC n hn
    have hR : ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 : ℝ) ^ k * (5 : ℝ) ^ n
        ≤ (C : ℝ) ^ k * ((5 : ℝ) ^ n) ^ k := by
      calc ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 : ℝ) ^ k * (5 : ℝ) ^ n
          = ((((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4) ^ k * 5 ^ n : ℕ) : ℝ) := by
            push_cast; ring
        _ ≤ ((C ^ k * (5 ^ n) ^ k : ℕ) : ℝ) := by exact_mod_cast h
        _ = (C : ℝ) ^ k * ((5 : ℝ) ^ n) ^ k := by push_cast; ring
    have hN : (0 : ℝ) < (5 : ℝ) ^ n := by positivity
    have hk1 : ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 : ℝ) ^ k
        ≤ (C : ℝ) ^ k * ((5 : ℝ) ^ n) ^ (k - 1) := by
      have hsplit : ((5 : ℝ) ^ n) ^ k = ((5 : ℝ) ^ n) ^ (k - 1) * (5 : ℝ) ^ n := by
        conv_lhs => rw [← Nat.sub_add_cancel hk]
        rw [pow_add, pow_one]
      rw [hsplit] at hR
      have hR2 : ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 : ℝ) ^ k * (5 : ℝ) ^ n
          ≤ ((C : ℝ) ^ k * ((5 : ℝ) ^ n) ^ (k - 1)) * (5 : ℝ) ^ n := by
        rw [mul_assoc]; exact hR
      exact le_of_mul_le_mul_right hR2 hN
    have hB : ((C : ℝ) * ((5 : ℝ) ^ n) ^ (1 - 1 / (k : ℝ))) ^ k
        = (C : ℝ) ^ k * ((5 : ℝ) ^ n) ^ (k - 1) := by
      rw [mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (5 : ℝ) ^ n),
        show (1 - 1 / (k : ℝ)) * ((k : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hk]; field_simp; ring,
        Real.rpow_natCast]
    apply le_of_pow_le_pow_left₀ (by exact_mod_cast hk.ne') (by positivity)
    rw [hB]
    exact hk1
  -- Big-O against the (1 - 1/k) power.
  have hbig : (fun n : ℕ => ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 : ℝ))
      =O[atTop] (fun n : ℕ => ((5 : ℝ) ^ n) ^ (1 - 1 / (k : ℝ))) :=
    Asymptotics.IsBigO.of_bound (C : ℝ) (by
      filter_upwards [eventually_ge_atTop N₀] with n hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact key n hn)
  -- The (1 - 1/k) power is Big-O of the (1 - 1/(2k)) power: the base is ≥ 1
  -- and the exponent only grows.
  have hstep : (fun n : ℕ => ((5 : ℝ) ^ n) ^ (1 - 1 / (k : ℝ)))
      =O[atTop] (fun n : ℕ => ((5 : ℝ) ^ n) ^ (1 - 1 / (2 * (k : ℝ)))) := by
    apply Asymptotics.IsBigO.of_bound (1 : ℝ)
    filter_upwards with n
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul]
    apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5))
    have h1 : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le hkR (by linarith [hkR])
    linarith
  exact hbig.trans hstep
