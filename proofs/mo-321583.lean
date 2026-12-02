import OMAStatements.S_mo_321583
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321583.main := by
  intro a q
  constructor
  · intro hq
    have hq0 : 0 < q := by linarith
    have hr : ‖q⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hq0)]
      exact inv_lt_one_of_one_lt₀ hq
    have hterm : ∀ n : ℕ+, (n : ℝ) ^ a / (1 - q ^ (n : ℕ))
        = -((n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) := by
      intro n
      have hQ : 1 < q ^ (n : ℕ) := one_lt_pow₀ hq n.ne_zero
      have h3 : q ^ (n : ℕ) ≠ 0 := by positivity
      have h2 : 1 - (q ^ (n : ℕ))⁻¹ ≠ 0 := by
        have := inv_lt_one_of_one_lt₀ hQ
        intro h
        linarith
      have h4 : q ^ (n : ℕ) - 1 ≠ 0 := by
        intro h
        linarith
      have hinv : (q ^ (n : ℕ))⁻¹ * q ^ (n : ℕ) = 1 := inv_mul_cancel₀ h3
      have hkey : (n : ℝ) ^ a * (q ^ (n : ℕ))⁻¹ / (1 - (q ^ (n : ℕ))⁻¹)
          = (n : ℝ) ^ a / (q ^ (n : ℕ) - 1) := by
        rw [div_eq_div_iff h2 h4]
        linear_combination ((n : ℝ) ^ a) * hinv
      rw [inv_pow, hkey, ← div_neg, neg_sub]
    have hs : Summable (fun n : ℕ+ => (n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) :=
      (summable_norm_pow_mul_geometric_div_one_sub a hr).comp_injective PNat.coe_injective
    refine ⟨?_, ?_⟩
    · rw [funext hterm]
      exact hs.neg
    · rw [tsum_congr hterm, tsum_neg, tsum_pow_div_one_sub_eq_tsum_sigma hr a]
  · intro hq0 hq1
    have hr : ‖q‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hq0]
      exact hq1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hs
      have h := hs.tendsto_cofinite_zero
      have h2 := h.eventually (gt_mem_nhds (zero_lt_one' ℝ))
      rw [Filter.eventually_cofinite] at h2
      have huniv : {n : ℕ+ | ¬ (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) < 1} = Set.univ := by
        ext n
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, not_lt]
        have hQ : q ^ (n : ℕ) < 1 := pow_lt_one₀ hq0.le hq1 n.ne_zero
        have hQ0 : 0 < q ^ (n : ℕ) := pow_pos hq0 _
        have hn0 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.one_le
        have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ a := one_le_pow₀ hn0
        rw [le_div_iff₀ (by linarith)]
        linarith
      rw [huniv] at h2
      exact Set.infinite_univ h2
    · intro N
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hQ : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
      have h1 : 1 - q ^ n ≠ 0 := by
        intro h
        linarith
      rw [div_eq_iff h1, add_mul, div_mul_cancel₀ _ h1]
      ring
    · exact (summable_norm_pow_mul_geometric_div_one_sub a hr).comp_injective PNat.coe_injective
    · exact tsum_pow_div_one_sub_eq_tsum_sigma hr a
