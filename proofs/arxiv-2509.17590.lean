import OMAStatements.S_arxiv_2509_17590
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_17590.main := by
  intro Ω _ P _ X σ hX hσ hmgf a ha
  generalize σ ^ 2 = s at hσ hmgf ⊢
  obtain ⟨τ, hτpos, hτsq⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ^ 2 = s :=
    ⟨Real.sqrt s, Real.sqrt_pos.mpr hσ, Real.sq_sqrt hσ.le⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (a + τ) / s := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := hσ.ne'
  have hlpos : 0 < l := by rw [hl]; exact div_pos (by linarith) hσ
  have hls : l * s = a + τ := by rw [hl]; field_simp
  have hpt : ∀ x : ℝ, (max (x - a) 0) ^ 2 ≤
      4 / l ^ 2 * Real.exp (-2 - l * a) * Real.exp (l * x) := by
    intro x
    have hpos : 0 ≤ 4 / l ^ 2 * Real.exp (-2 - l * a) * Real.exp (l * x) := by positivity
    rcases le_or_gt x a with hxa | hxa
    · rw [max_eq_right (by linarith)]; simpa using hpos
    · rw [max_eq_left (by linarith)]
      have h1 : l * (x - a) / 2 ≤ Real.exp (l * (x - a) / 2 - 1) := by
        have := Real.add_one_le_exp (l * (x - a) / 2 - 1); linarith
      have h0 : 0 ≤ l * (x - a) / 2 := by
        have : 0 < x - a := by linarith
        positivity
      have h2 : (l * (x - a) / 2) ^ 2 ≤ Real.exp (l * (x - a) - 2) := by
        calc (l * (x - a) / 2) ^ 2 ≤ Real.exp (l * (x - a) / 2 - 1) ^ 2 :=
              pow_le_pow_left₀ h0 h1 2
          _ = Real.exp (l * (x - a) - 2) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have h3 : 4 / l ^ 2 * Real.exp (-2 - l * a) * Real.exp (l * x) =
          4 / l ^ 2 * Real.exp (l * (x - a) - 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have h4 : (x - a) ^ 2 = 4 / l ^ 2 * (l * (x - a) / 2) ^ 2 := by field_simp; norm_num
      rw [h3, h4]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hC : 0 ≤ 4 / l ^ 2 * Real.exp (-2 - l * a) := by positivity
  have hreal : 4 / l ^ 2 * Real.exp (-2 - l * a) * Real.exp (l ^ 2 * s / 2) ≤
      2 * s * Real.exp (-(a ^ 2 / (2 * s))) := by
    have h5 : -2 - l * a + l ^ 2 * s / 2 = -(3 / 2) + -(a ^ 2 / (2 * s)) := by
      have e1 : l ^ 2 * s = l * (a + τ) := by rw [← hls]; ring
      rw [e1, hl]
      field_simp
      linear_combination hτsq
    have hE : Real.exp (-2 - l * a) * Real.exp (l ^ 2 * s / 2) =
        Real.exp (-(3 / 2)) * Real.exp (-(a ^ 2 / (2 * s))) := by
      rw [← Real.exp_add, ← Real.exp_add, h5]
    have h6 : 1 ≤ s * l ^ 2 := by
      have e2 : s * (s * l ^ 2) = (a + τ) ^ 2 := by rw [← hls]; ring
      have : s * 1 ≤ s * (s * l ^ 2) := by rw [e2, mul_one, ← hτsq]; nlinarith
      exact le_of_mul_le_mul_left this hσ
    have h7 : 4 / l ^ 2 ≤ 4 * s := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h8 : Real.exp (-(3 / 2)) ≤ 1 / 2 := by
      have hE1 : (5 : ℝ) / 2 ≤ Real.exp (3 / 2) := by
        have := Real.add_one_le_exp (3 / 2 : ℝ); linarith
      have hE2 : Real.exp (-(3 / 2)) * Real.exp (3 / 2) = 1 := by
        rw [← Real.exp_add]; simp
      have hE3 : 0 < Real.exp (-(3 / 2)) := Real.exp_pos _
      nlinarith [mul_nonneg hE3.le (sub_nonneg.mpr hE1)]
    have hG : 0 < Real.exp (-(a ^ 2 / (2 * s))) := Real.exp_pos _
    calc 4 / l ^ 2 * Real.exp (-2 - l * a) * Real.exp (l ^ 2 * s / 2)
        = 4 / l ^ 2 * (Real.exp (-(3 / 2)) * Real.exp (-(a ^ 2 / (2 * s)))) := by
          rw [mul_assoc, hE]
      _ ≤ 4 * s * (1 / 2 * Real.exp (-(a ^ 2 / (2 * s)))) :=
          mul_le_mul h7 (mul_le_mul_of_nonneg_right h8 hG.le) (by positivity) (by positivity)
      _ = 2 * s * Real.exp (-(a ^ 2 / (2 * s))) := by ring
  calc ∫⁻ ω, ENNReal.ofReal ((max (X ω - a) 0) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (4 / l ^ 2 * Real.exp (-2 - l * a)) *
          ENNReal.ofReal (Real.exp (l * X ω)) ∂P := by
        refine lintegral_mono (fun ω => ?_)
        beta_reduce
        rw [← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (hpt (X ω))
    _ = ENNReal.ofReal (4 / l ^ 2 * Real.exp (-2 - l * a)) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (l * X ω)) ∂P := by
        rw [lintegral_const_mul]
        exact (Real.measurable_exp.comp (hX.const_mul l)).ennreal_ofReal
    _ ≤ ENNReal.ofReal (4 / l ^ 2 * Real.exp (-2 - l * a)) *
          ENNReal.ofReal (Real.exp (l ^ 2 * s / 2)) := by
        gcongr
        exact hmgf l hlpos
    _ = ENNReal.ofReal (4 / l ^ 2 * Real.exp (-2 - l * a) * Real.exp (l ^ 2 * s / 2)) := by
        rw [ENNReal.ofReal_mul hC]
    _ ≤ ENNReal.ofReal (2 * s * Real.exp (-(a ^ 2 / (2 * s)))) :=
        ENNReal.ofReal_le_ofReal hreal
