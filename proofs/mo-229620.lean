import OMAStatements.S_mo_229620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229620.main := by
  intro q hq
  have hne : ∀ k : ℕ, 1 ≤ k → (1 - q ^ k) ≠ 0 := by
    intro k hk h
    have h1 : q ^ k = 1 := by linear_combination -h
    have : ‖q ^ k‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    rw [h1, norm_one] at this; exact lt_irrefl _ this
  have hP : ∀ n : ℕ, (∏ k ∈ Finset.Icc 1 n, (1 - q ^ k)) ≠ 0 := by
    intro n
    rw [Finset.prod_ne_zero_iff]
    intro k hk; exact hne k (Finset.mem_Icc.mp hk).1
  have key := FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto ℂ
    (fun n : ℕ => (∏ k ∈ Finset.Icc 1 n, (1 - q ^ k))⁻¹) (r := 1) one_ne_zero ?_
  · simpa using key
  have hfun : (fun n : ℕ => ‖(∏ k ∈ Finset.Icc 1 n, (1 - q ^ k))⁻¹‖ /
      ‖(∏ k ∈ Finset.Icc 1 n.succ, (1 - q ^ k))⁻¹‖) = fun n => ‖1 - q ^ (n+1)‖ := by
    funext n
    rw [Finset.prod_Icc_succ_top (by omega), norm_inv, norm_inv, norm_mul]
    have h1 := norm_ne_zero_iff.mpr (hP n)
    have h2 := norm_ne_zero_iff.mpr (hne (n+1) (by omega))
    field_simp
  rw [hfun]
  have ht : Filter.Tendsto (fun n : ℕ => q ^ (n+1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (Filter.tendsto_add_atTop_nat 1)
  have := ((tendsto_const_nhds (x := (1:ℂ))).sub ht).norm
  simpa using this
