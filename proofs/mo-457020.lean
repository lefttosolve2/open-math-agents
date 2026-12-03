import OMAStatements.S_mo_457020

namespace OMA.X_mo_457020
open Filter Topology Asymptotics

theorem X_main : ∀ k : ℕ,
    ¬ IntervalIntegrable (fun r : ℝ => r^(2*k+1)/(1-r^2))
      MeasureTheory.volume (1/2) 1 := by
  intro k
  set n := 2 * k + 1
  set C : ℝ := 4 * 2 ^ n
  have hev : ∀ᶠ x in 𝓝[≠] (1 : ℝ), x ∈ Set.Ioo (1/2 : ℝ) (3/2) ∧ x ≠ 1 := by
    have h1 : ∀ᶠ x in 𝓝[≠] (1 : ℝ), x ∈ Set.Ioo (1/2 : ℝ) (3/2) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    have h2 : ∀ᶠ x in 𝓝[≠] (1 : ℝ), x ≠ 1 := self_mem_nhdsWithin
    exact h1.and h2
  have hf : (fun x : ℝ => (x - 1)⁻¹) =O[𝓝[≠] (1 : ℝ)] (fun r : ℝ => r^n/(1-r^2)) := by
    apply IsBigO.of_bound C
    filter_upwards [hev] with x ⟨⟨hxa, hxb⟩, hx1⟩
    have hx0 : 0 < x := by linarith
    have hxm : x - 1 ≠ 0 := sub_ne_zero.2 hx1
    have hpos : 0 < |x - 1| := abs_pos.2 hxm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_div, abs_of_pos (pow_pos hx0 _)]
    have habs : |1 - x ^ 2| = |x - 1| * (1 + x) := by
      rw [show 1 - x ^ 2 = -(x - 1) * (1 + x) by ring, abs_mul, abs_neg,
        abs_of_pos (by linarith : (0:ℝ) < 1 + x)]
    rw [habs]
    have key : C * (x ^ n / (|x - 1| * (1 + x))) = (C * x ^ n / (1 + x)) / |x - 1| := by
      field_simp
    rw [key, inv_eq_one_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    rw [le_div_iff₀ (by linarith), one_mul]
    have hp : (1/2 : ℝ) ^ n ≤ x ^ n := pow_le_pow_left₀ (by norm_num) hxa.le _
    have h22 : (2 : ℝ) ^ n * (1/2) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have : C * x ^ n ≥ 4 := by
      have := mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ C)
      have hC : C * (1/2) ^ n = 4 := by
        show 4 * 2 ^ n * (1/2) ^ n = 4
        rw [mul_assoc, h22, mul_one]
      linarith
    linarith
  exact not_intervalIntegrable_of_sub_inv_isBigO_punctured hf (by norm_num)
    (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by norm_num, le_refl _⟩)

end OMA.X_mo_457020

theorem OMA.solution : type_of% @OMA.S_mo_457020.main := OMA.X_mo_457020.X_main
