import OMAStatements.S_arxiv_2503_04255
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_04255.main := by
  intro f g r u
  ext i j
  simp only [OMA.S_arxiv_2503_04255.starPair, OMA.S_arxiv_2503_04255.separable,
    Matrix.hadamard_apply]
  rw [Measure.volume_eq_prod]
  have : (fun z : ℝ × ℝ => (f i : ℝ → ℝ) z.1 * (g i : ℝ → ℝ) z.2 *
      ((r j : ℝ → ℝ) z.1 * (u j : ℝ → ℝ) z.2)) =
      fun z : ℝ × ℝ => ((f i : ℝ → ℝ) z.1 * (r j : ℝ → ℝ) z.1) *
        ((g i : ℝ → ℝ) z.2 * (u j : ℝ → ℝ) z.2) := by
    funext z
    ring
  rw [this]
  exact integral_prod_mul (fun x : ℝ => (f i : ℝ → ℝ) x * (r j : ℝ → ℝ) x)
    (fun y : ℝ => (g i : ℝ → ℝ) y * (u j : ℝ → ℝ) y)
