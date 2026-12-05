import OMAStatements.S_arxiv_2607_28614
import Mathlib

/-!
The system is triangular. Since `p ≤ 1` and `t, s ≥ 1`, both `t + s` and
`t + s - (2 p - 1) t` are positive. The first equation gives the first coordinate and the second
equation then gives the second one, and conversely the stated vector satisfies both equations.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp _ ht hs x
  have hT : t + s ≠ 0 := (by linarith : (0 : ℝ) < t + s).ne'
  have hDpos : 0 < t + s - (2 * p - 1) * t := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t) (by linarith [hp.2] : (0 : ℝ) ≤ 1 - p)]
  have hD : t + s - (2 * p - 1) * t ≠ 0 := hDpos.ne'
  have hu : (t + s) * (t + s)⁻¹ = 1 := mul_inv_cancel₀ hT
  have hv : (t + s - (2 * p - 1) * t) * (t + s - (2 * p - 1) * t)⁻¹ = 1 := mul_inv_cancel₀ hD
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    change (∑ j, OMA.S_arxiv_2607_28614.driftMatrix p t s 0 j * x j) +
      OMA.S_arxiv_2607_28614.driftOffset l t s 0 = 0 at h0
    change (∑ j, OMA.S_arxiv_2607_28614.driftMatrix p t s 1 j * x j) +
      OMA.S_arxiv_2607_28614.driftOffset l t s 1 = 0 at h1
    rw [Fin.sum_univ_two] at h0 h1
    change ((2 * p - 1) * t / (t + s) - 1) * x 0 + 0 * x 1 + (2 * l - 1) * t * s / (t + s) = 0
      at h0
    change (2 * p - 1) * s / (t + s) * x 0 + -1 * x 1 + (2 * l - 1) * s ^ 2 / (t + s) = 0 at h1
    have m0 : x 0 * (t + s - (2 * p - 1) * t) = (2 * l - 1) * t * s := by
      linear_combination (-(t + s)) * h0 +
        ((2 * p - 1) * t * x 0 + (2 * l - 1) * t * s) * hu
    have m1 : x 1 * (t + s - (2 * p - 1) * t) = (2 * l - 1) * s ^ 2 := by
      linear_combination (-(t + s - (2 * p - 1) * t)) * h1 +
        ((2 * p - 1) * s * (t + s)⁻¹) * m0 + ((2 * l - 1) * s * s) * hu
    have hx0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hD]
      exact m0
    have hx1 : x 1 = (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hD]
      exact m1
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  · rintro rfl
    ext i
    change (∑ j, OMA.S_arxiv_2607_28614.driftMatrix p t s i j *
      (![(2 * l - 1) * t * s / (t + s - (2 * p - 1) * t),
        (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t)] : Fin 2 → ℝ) j) +
      OMA.S_arxiv_2607_28614.driftOffset l t s i = 0
    rw [Fin.sum_univ_two]
    fin_cases i
    · change ((2 * p - 1) * t / (t + s) - 1) * ((2 * l - 1) * t * s / (t + s - (2 * p - 1) * t)) +
        0 * ((2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t)) +
        (2 * l - 1) * t * s / (t + s) = 0
      linear_combination ((2 * l - 1) * t * s * (t + s - (2 * p - 1) * t)⁻¹) * hu -
        ((2 * l - 1) * t * s * (t + s)⁻¹) * hv
    · change (2 * p - 1) * s / (t + s) * ((2 * l - 1) * t * s / (t + s - (2 * p - 1) * t)) +
        -1 * ((2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t)) +
        (2 * l - 1) * s ^ 2 / (t + s) = 0
      linear_combination ((2 * l - 1) * s ^ 2 * (t + s - (2 * p - 1) * t)⁻¹) * hu -
        ((2 * l - 1) * s ^ 2 * (t + s)⁻¹) * hv
