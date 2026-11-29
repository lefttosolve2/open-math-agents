import OMAStatements.S_mo_163081

-- Problem: Sub-Gaussianity of the derivative of a random function (MathOverflow 163081)
-- Counterexample, following the answer's observation that a sub-Gaussian variable has mean 0:
-- f(z) = z on a one-point probability space is sub-Gaussian at z = 0, but f'(0) = 1 is not.

namespace OMA.P163081

open MeasureTheory ProbabilityTheory

theorem not_subG_one (c : NNReal) :
    ¬ HasSubgaussianMGF (fun _ : Unit => (1 : ℝ)) c (Measure.dirac ()) := by
  intro h
  have hle := h.mgf_le (1 / ((c : ℝ) + 1))
  have hc : (0 : ℝ) ≤ c := c.2
  simp [mgf] at hle
  have hpos : (0 : ℝ) < (c : ℝ) + 1 := by linarith
  have key : 1 / ((c : ℝ) + 1) ≤ (c : ℝ) * (1 / ((c : ℝ) + 1)) ^ 2 / 2 := by
    simpa using hle
  rw [div_pow, one_pow] at key
  have h1 : (c : ℝ) * (1 / ((c : ℝ) + 1) ^ 2) / 2 = (c : ℝ) / (2 * ((c : ℝ) + 1) ^ 2) := by
    field_simp
  rw [h1, div_le_div_iff₀ hpos (by positivity)] at key
  nlinarith

theorem subG_zero : HasSubgaussianMGF (fun _ : Unit => (0 : ℝ)) 0 (Measure.dirac ()) where
  integrable_exp_mul t := by simp
  mgf_le t := by simp [mgf]

end OMA.P163081

open MeasureTheory ProbabilityTheory OMA.P163081 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163081.main) := by
  intro H
  obtain ⟨c', hc'⟩ := H Unit (Measure.dirac ()) inferInstance (fun z _ => z) 0 0
    (fun _ => differentiable_id) subG_zero
  apply not_subG_one c'
  simpa using hc'
