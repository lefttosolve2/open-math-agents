import OMAStatements.S_mo_229620

-- Problem: radius of convergence of a basic hypergeometric series (MathOverflow 229620)
-- Upstream: formal-conjectures statements/mo-229620.lean (declaration OMA.S_mo_229620.main)
-- Credit: @yhay81
-- Ratio test: the ratio of consecutive coefficients is `‖1 - q^(n+1)‖`, which tends to `1`.

namespace OMA.P229620

open Filter Topology

theorem factor_ne (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : 1 ≤ k) : (1 : ℂ) - q ^ k ≠ 0 := by
  intro h
  have h1 : q ^ k = 1 := by linear_combination -h
  have h2 : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

theorem prod_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) : ∏ k ∈ Finset.Icc 1 n, (1 - q ^ k) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  exact factor_ne q hq k (Finset.mem_Icc.1 hk).1

theorem ratio (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖(∏ k ∈ Finset.Icc 1 n, (1 - q ^ k))⁻¹‖ / ‖(∏ k ∈ Finset.Icc 1 (n + 1), (1 - q ^ k))⁻¹‖
      = ‖1 - q ^ (n + 1)‖ := by
  rw [Finset.prod_Icc_succ_top (by omega)]
  have hp := prod_ne q hq n
  have hf := factor_ne q hq (n + 1) (by omega)
  rw [norm_inv, norm_inv, norm_mul]
  have hp' : ‖∏ k ∈ Finset.Icc 1 n, (1 - q ^ k)‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have hf' : ‖1 - q ^ (n + 1)‖ ≠ 0 := norm_ne_zero_iff.2 hf
  field_simp

theorem tend (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => ‖1 - q ^ (n + 1)‖) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have h1 : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) :=
    h0.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => (1 : ℂ) - q ^ (n + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h1
  have h3 := h2.norm
  simpa using h3

end OMA.P229620

open OMA.P229620 in
theorem OMA.solution : type_of% @OMA.S_mo_229620.main := by
  intro q hq
  have h := FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto ℂ
    (fun n : ℕ => (∏ k ∈ Finset.Icc 1 n, (1 - q ^ k))⁻¹) (r := 1) one_ne_zero ?_
  · simpa using h
  · have e : (fun n : ℕ => ‖(∏ k ∈ Finset.Icc 1 n, (1 - q ^ k))⁻¹‖ /
        ‖(∏ k ∈ Finset.Icc 1 n.succ, (1 - q ^ k))⁻¹‖) = fun n : ℕ => ‖1 - q ^ (n + 1)‖ := by
      funext n
      exact ratio q hq n
    simp only [e, NNReal.coe_one]
    exact tend q hq
