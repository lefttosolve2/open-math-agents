import OMAStatements.S_mse_327474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_327474.main := by
  have e : ∀ x : ℝ, 0 ≤ x → Real.sqrt (x + 1) - Real.sqrt x = 1 / (Real.sqrt (x + 1) + Real.sqrt x) := by
    intro x hx
    have h1 := Real.sq_sqrt hx
    have h2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ x + 1)
    have hp : 0 < Real.sqrt (x + 1) + Real.sqrt x :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)
    rw [eq_div_iff hp.ne']
    have h3 : (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x)
        = Real.sqrt (x + 1) ^ 2 - Real.sqrt x ^ 2 := by ring
    rw [h3, h1, h2]
    ring
  have hf : ∀ n : ℕ, Real.sqrt ((n : ℝ) + 1 + 1) - Real.sqrt ((n : ℝ) + 1)
      = 1 / (Real.sqrt ((n : ℝ) + 1 + 1) + Real.sqrt ((n : ℝ) + 1)) := fun n => e _ (by positivity)
  have hden : ∀ n : ℕ, 0 < Real.sqrt ((n : ℝ) + 1 + 1) + Real.sqrt ((n : ℝ) + 1) := fun n =>
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
  have hanti : Antitone (fun n : ℕ => Real.sqrt ((n : ℝ) + 1 + 1) - Real.sqrt ((n : ℝ) + 1)) := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    show Real.sqrt (((n + 1 : ℕ) : ℝ) + 1 + 1) - Real.sqrt (((n + 1 : ℕ) : ℝ) + 1)
      ≤ Real.sqrt ((n : ℝ) + 1 + 1) - Real.sqrt ((n : ℝ) + 1)
    rw [hf, hf]
    apply one_div_le_one_div_of_le (hden n)
    push_cast
    exact add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
  have h0 : Filter.Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1 + 1) - Real.sqrt ((n : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    have hs : Filter.Tendsto (fun n : ℕ => (Real.sqrt ((n : ℝ) + 1))⁻¹) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hs
    · rw [hf]
      exact (one_div_pos.mpr (hden n)).le
    · rw [hf, ← one_div]
      apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      linarith [Real.sqrt_nonneg ((n : ℝ) + 1 + 1)]
  obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero h0
  refine ⟨-l, ?_⟩
  refine Filter.Tendsto.congr (fun N => ?_) hl.neg
  beta_reduce
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring
