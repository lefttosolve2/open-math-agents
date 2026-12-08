import Mathlib

/-!
# Mean squared error of the mean in recursive Gaussian resampling
Source: https://mathoverflow.net/questions/472380
The asker studies the model-collapse recursion of Shumailov et al. (The Curse of Recursion): at
stage `n` one holds a Gaussian `N(m_n, s_n)`, draws `M` fresh samples from it, and takes the
sample mean and the unbiased sample variance as the next parameters. The asker cannot compute
`E[(m_n - mu)^2]` (and the mean of the variance) that enter the Wasserstein-2 distance.

Here `Z n j` are the i.i.d. standard normal innovations of stage `n`; the `j`-th sample at stage
`n` is `m_n + sqrt(s_n) * Z n j`. We prove: `E[(m_n - mu)^2] = n * v / M` and `E[s_n] = v`
(unbiasedness of the variance step), for every `n`, for `M >= 2` samples per stage.
-/

namespace OMA.S_mo_472380

open MeasureTheory ProbabilityTheory

/-- One resampling step: from the sample `x + sqrt s * z_j` (j < M) compute the sample mean and the
unbiased sample variance. -/
noncomputable def step (M : ℕ) (zs : Fin M → ℝ) (x s : ℝ) : ℝ × ℝ :=
  (x + Real.sqrt s * ((∑ j, zs j) / M),
   s * ((∑ j, (zs j - (∑ i, zs i) / M) ^ 2) / ((M : ℝ) - 1)))

/-- The parameters (mean, variance) of the `n`-th generation. -/
noncomputable def state {Ω : Type} (M : ℕ) (μ v : ℝ) (Z : ℕ → Fin M → Ω → ℝ) :
    ℕ → Ω → ℝ × ℝ
  | 0 => fun _ => (μ, v)
  | n + 1 => fun ω =>
      step M (fun j => Z n j ω) (state M μ v Z n ω).1 (state M μ v Z n ω).2

theorem main : ∀ (M : ℕ), 2 ≤ M → ∀ (μ v : ℝ), 0 < v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : ℕ → Fin M → Ω → ℝ),
    (∀ n j, Measurable (Z n j)) →
    iIndepFun (fun p : ℕ × Fin M => Z p.1 p.2) P →
    (∀ n j, HasLaw (Z n j) (gaussianReal 0 1) P) →
    ∀ n : ℕ,
      ∫ ω, ((state M μ v Z n ω).1 - μ) ^ 2 ∂P = n * v / M ∧
      ∫ ω, (state M μ v Z n ω).2 ∂P = v := by
  sorry

end OMA.S_mo_472380
