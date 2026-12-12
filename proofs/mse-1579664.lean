import OMAStatements.S_mse_1579664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1579664.main := by
  rintro ⟨L, hL⟩
  have e : ∀ n : ℕ, ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by
    intro n
    norm_num
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h0 : Filter.Tendsto (fun n : ℕ => ((1 / ((n : ℚ) + 1) : ℚ) : ℝ)) Filter.atTop (nhds 0) := by
    simp_rw [e]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun n : ℕ => Real.sqrt 2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ))
      Filter.atTop (nhds 0) := by
    have := h0.const_mul (Real.sqrt 2)
    rwa [mul_zero] at this
  have hne1 : ∀ n : ℕ, ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) ≠ 0 := fun n => by
    rw [e]
    exact (hpos n).ne'
  have hne2 : ∀ n : ℕ, Real.sqrt 2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) ≠ 0 := fun n =>
    mul_ne_zero (by positivity) (hne1 n)
  have hw : ∀ s : ℕ → ℝ, Filter.Tendsto s Filter.atTop (nhds 0) → (∀ n, s n ≠ 0) →
      Filter.Tendsto s Filter.atTop (nhdsWithin 0 {0}ᶜ) := fun s hs hne =>
    tendsto_nhdsWithin_iff.mpr ⟨hs, Filter.Eventually.of_forall hne⟩
  have hA := hL.comp (hw _ h0 hne1)
  have hB := hL.comp (hw _ h2 hne2)
  have hA' : ({x : ℝ | Irrational x}.indicator (fun _ => (1 : ℝ)) ∘
      fun n : ℕ => ((1 / ((n : ℚ) + 1) : ℚ) : ℝ)) = fun _ => 0 := by
    funext n
    simp only [Function.comp_apply]
    exact Set.indicator_of_notMem (Rat.not_irrational _) _
  have hB' : ({x : ℝ | Irrational x}.indicator (fun _ => (1 : ℝ)) ∘
      fun n : ℕ => Real.sqrt 2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ)) = fun _ => 1 := by
    funext n
    simp only [Function.comp_apply]
    have hq : (1 / ((n : ℚ) + 1) : ℚ) ≠ 0 := by positivity
    exact Set.indicator_of_mem (irrational_sqrt_two.mul_ratCast hq) _
  rw [hA'] at hA
  rw [hB'] at hB
  have hL0 := tendsto_nhds_unique hA tendsto_const_nhds
  have hL1 := tendsto_nhds_unique hB tendsto_const_nhds
  linarith
