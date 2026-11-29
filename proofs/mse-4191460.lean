import OMAStatements.S_mse_4191460

open OMA.S_mse_4191460
open scoped ArithmeticFunction.sigma

theorem OMA.solution : type_of% @OMA.S_mse_4191460.main := by
  intro p k m hp h5
  have hpq : (5 : ℚ) ≤ p := by exact_mod_cast h5
  have hp₁ : 0 < (p : ℚ)-1 := by linarith
  have hpₖ : 0 < (p : ℚ)^k := by positivity
  have hsum : (σ 1 (p^k) : ℚ) * ((p : ℚ)-1) = (p : ℚ)^(k+1)-1 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hp]
    push_cast
    simpa using geom_sum_mul (p : ℚ) (k+1)
  have hI : abundancy (p^k) < (5/4 : ℚ) := by
    calc
      abundancy (p^k) < (p : ℚ)/((p : ℚ)-1) := by
        apply (lt_div_iff₀ hp₁).2
        calc
          abundancy (p^k) * ((p : ℚ)-1) =
              ((σ 1 (p^k) : ℚ) * ((p : ℚ)-1)) / (p : ℚ)^k := by
            unfold abundancy
            push_cast
            ring
          _ = (p : ℚ) - 1/(p : ℚ)^k := by
            rw [hsum, pow_succ, sub_div]
            field_simp
          _ < (p : ℚ) := by
            have ht : 0 < 1/(p : ℚ)^k := by positivity
            linarith
      _ ≤ (5/4 : ℚ) := by
        apply (div_le_iff₀ hp₁).2
        linarith
  refine ⟨hI, ?_⟩
  intro hc hm hperfect
  have hmul : abundancy (p^k) * abundancy (m^2) = 2 := by
    unfold abundancy
    rw [div_mul_div_comm]
    have hs := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
      ((hc.pow_left k).pow_right 2)
    have hs' : σ 1 (p^k) * σ 1 (m^2) = 2*(p^k*m^2) := hs.symm.trans hperfect
    rw [← Nat.cast_mul, hs']
    push_cast
    field_simp
  have hmI : 0 < abundancy (m^2) := by
    by_contra! hnon
    have hnon' : 0 ≤ abundancy (p^k) := by unfold abundancy; positivity
    linarith [mul_nonpos_of_nonneg_of_nonpos hnon' hnon]
  have hlt := mul_lt_mul_of_pos_right hI hmI
  linarith