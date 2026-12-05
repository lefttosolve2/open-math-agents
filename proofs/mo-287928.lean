import OMAStatements.S_mo_287928
import Mathlib

/-- Explicit formula for the squared Frobenius distance. -/
theorem OMA.aux_formula (a b c μ ν : ℝ) (w : Fin 3 → ℝ) :
    OMA.S_mo_287928.errorSq ![a,b,c] μ ν w =
      (a - μ - (ν - μ) * w 0 ^ 2) ^ 2 + (b - μ - (ν - μ) * w 1 ^ 2) ^ 2
        + (c - μ - (ν - μ) * w 2 ^ 2) ^ 2
        + 2 * (ν - μ) ^ 2 * ((w 0 * w 1) ^ 2 + (w 0 * w 2) ^ 2 + (w 1 * w 2) ^ 2) := by
  simp [OMA.S_mo_287928.errorSq, Fin.sum_univ_three, Matrix.diagonal, Matrix.vecMulVec_apply,
    Matrix.add_apply, Matrix.smul_apply]
  ring

/-- The pure real inequality behind the lower bound. -/
theorem OMA.aux_key (a b c μ t p0 p1 p2 : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hs : p0 + p1 + p2 = 1) (h1 : (a-b)^2 ≤ (a-c)^2) (h2 : (a-b)^2 ≤ (b-c)^2) :
    (a-b)^2/2 ≤ (a-μ-t*p0)^2 + (b-μ-t*p1)^2 + (c-μ-t*p2)^2
      + 2*t^2*(p0*p1 + p0*p2 + p1*p2) := by
  obtain rfl : p2 = 1 - p0 - p1 := by linarith
  have id : (a-μ-t*p0)^2 + (b-μ-t*p1)^2 + (c-μ-t*(1 - p0 - p1))^2
      + 2*t^2*(p0*p1 + p0*(1 - p0 - p1) + p1*(1 - p0 - p1))
      = (t - (p0*(a-μ) + p1*(b-μ) + (1-p0-p1)*(c-μ)))^2
        + (p0*p1*(a-b)^2 + p0*(1-p0-p1)*(a-c)^2 + p1*(1-p0-p1)*(b-c)^2)
        + ((1-p0-p1)*((a-μ)^2+(b-μ)^2) + p1*((a-μ)^2+(c-μ)^2) + p0*((b-μ)^2+(c-μ)^2)) := by
    ring
  have hT : 0 ≤ (t - (p0*(a-μ) + p1*(b-μ) + (1-p0-p1)*(c-μ)))^2 := sq_nonneg _
  have hV : 0 ≤ p0*p1*(a-b)^2 + p0*(1-p0-p1)*(a-c)^2 + p1*(1-p0-p1)*(b-c)^2 := by
    have v1 := mul_nonneg (mul_nonneg hp0 hp1) (sq_nonneg (a-b))
    have v2 := mul_nonneg (mul_nonneg hp0 hp2) (sq_nonneg (a-c))
    have v3 := mul_nonneg (mul_nonneg hp1 hp2) (sq_nonneg (b-c))
    exact add_nonneg (add_nonneg v1 v2) v3
  have e1 : (a-b)^2/2 ≤ (a-μ)^2+(b-μ)^2 := by nlinarith [sq_nonneg ((a-μ)+(b-μ))]
  have e2 : (a-b)^2/2 ≤ (a-μ)^2+(c-μ)^2 := by nlinarith [sq_nonneg ((a-μ)+(c-μ))]
  have e3 : (a-b)^2/2 ≤ (b-μ)^2+(c-μ)^2 := by nlinarith [sq_nonneg ((b-μ)+(c-μ))]
  have hW : (a-b)^2/2 ≤ (1-p0-p1)*((a-μ)^2+(b-μ)^2) + p1*((a-μ)^2+(c-μ)^2)
      + p0*((b-μ)^2+(c-μ)^2) := by
    have f1 := mul_le_mul_of_nonneg_left e1 hp2
    have f2 := mul_le_mul_of_nonneg_left e2 hp1
    have f3 := mul_le_mul_of_nonneg_left e3 hp0
    have f4 : (a-b)^2/2 = (1-p0-p1)*((a-b)^2/2) + p1*((a-b)^2/2) + p0*((a-b)^2/2) := by ring
    rw [f4]
    exact add_le_add (add_le_add f1 f2) f3
  rw [id]
  have hTV := add_nonneg hT hV
  exact le_trans hW (le_add_of_nonneg_left hTV)

theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
  intro A hA σ a b c h1 h2
  clear_value a b c
  refine ⟨?_, ?_⟩
  · rw [OMA.aux_formula]
    simp
    ring
  · intro μ ν w hw
    rw [OMA.aux_formula]
    have hs : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
      rw [← hw, Fin.sum_univ_three]
    have key := OMA.aux_key a b c μ (ν - μ) (w 0 ^ 2) (w 1 ^ 2) (w 2 ^ 2)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hs h1 h2
    have e : (a - μ - (ν - μ) * w 0 ^ 2) ^ 2 + (b - μ - (ν - μ) * w 1 ^ 2) ^ 2
        + (c - μ - (ν - μ) * w 2 ^ 2) ^ 2
        + 2 * (ν - μ) ^ 2 * ((w 0 * w 1) ^ 2 + (w 0 * w 2) ^ 2 + (w 1 * w 2) ^ 2)
        = (a-μ-(ν - μ)*w 0 ^ 2)^2 + (b-μ-(ν - μ)*w 1 ^ 2)^2 + (c-μ-(ν - μ)*w 2 ^ 2)^2
          + 2*(ν - μ)^2*(w 0 ^ 2*w 1 ^ 2 + w 0 ^ 2*w 2 ^ 2 + w 1 ^ 2*w 2 ^ 2) := by
      ring
    rw [e]
    exact key
