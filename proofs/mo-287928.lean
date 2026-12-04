import OMAStatements.S_mo_287928

namespace OMA.X_mo_287928
open OMA.S_mo_287928

theorem expand (a b c μ ν : ℝ) (w : Fin 3 → ℝ) :
    errorSq ![a, b, c] μ ν w =
      (a - μ - (ν - μ) * w 0 ^ 2) ^ 2 + (b - μ - (ν - μ) * w 1 ^ 2) ^ 2 +
      (c - μ - (ν - μ) * w 2 ^ 2) ^ 2 +
      2 * (ν - μ) ^ 2 * (w 0 ^ 2 * w 1 ^ 2 + w 0 ^ 2 * w 2 ^ 2 + w 1 ^ 2 * w 2 ^ 2) := by
  simp [errorSq, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  ring

theorem core2 (e0 e1 e2 t x y z D : ℝ) (h01 : D ≤ (e0 - e1) ^ 2) (h02 : D ≤ (e0 - e2) ^ 2)
    (h12 : D ≤ (e1 - e2) ^ 2) (hw : x + y + z = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    D / 2 ≤ (e0 - t * x) ^ 2 + (e1 - t * y) ^ 2 + (e2 - t * z) ^ 2 +
      2 * t ^ 2 * (x * y + x * z + y * z) := by
  have hF : (e0 - t * x) ^ 2 + (e1 - t * y) ^ 2 + (e2 - t * z) ^ 2 +
      2 * t ^ 2 * (x * y + x * z + y * z) =
      e0 ^ 2 + e1 ^ 2 + e2 ^ 2 - 2 * t * (e0 * x + e1 * y + e2 * z) + t ^ 2 * (x + y + z) ^ 2 := by
    ring
  rw [hF, hw, one_pow, mul_one]
  have hts : e0 ^ 2 + e1 ^ 2 + e2 ^ 2 - 2 * t * (e0 * x + e1 * y + e2 * z) + t ^ 2 =
      e0 ^ 2 + e1 ^ 2 + e2 ^ 2 - (e0 * x + e1 * y + e2 * z) ^ 2 +
        (t - (e0 * x + e1 * y + e2 * z)) ^ 2 := by ring
  have hsq := sq_nonneg (t - (e0 * x + e1 * y + e2 * z))
  have hid : (x + y + z) * (x * e0 ^ 2 + y * e1 ^ 2 + z * e2 ^ 2) - (e0 * x + e1 * y + e2 * z) ^ 2 =
      x * y * (e0 - e1) ^ 2 + x * z * (e0 - e2) ^ 2 + y * z * (e1 - e2) ^ 2 := by ring
  rw [hw, one_mul] at hid
  have hpos : 0 ≤ x * y * (e0 - e1) ^ 2 + x * z * (e0 - e2) ^ 2 + y * z * (e1 - e2) ^ 2 := by
    positivity
  have hrest : e0 ^ 2 + e1 ^ 2 + e2 ^ 2 - (x * e0 ^ 2 + y * e1 ^ 2 + z * e2 ^ 2) =
      x * (e1 ^ 2 + e2 ^ 2) + y * (e0 ^ 2 + e2 ^ 2) + z * (e0 ^ 2 + e1 ^ 2) := by
    have : e0 ^ 2 + e1 ^ 2 + e2 ^ 2 = (x + y + z) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by rw [hw]; ring
    rw [this]; ring
  have p12 : D / 2 ≤ e1 ^ 2 + e2 ^ 2 := by
    have := sq_nonneg (e1 + e2)
    have : (e1 - e2) ^ 2 + (e1 + e2) ^ 2 = 2 * (e1 ^ 2 + e2 ^ 2) := by ring
    linarith
  have p02 : D / 2 ≤ e0 ^ 2 + e2 ^ 2 := by
    have := sq_nonneg (e0 + e2)
    have : (e0 - e2) ^ 2 + (e0 + e2) ^ 2 = 2 * (e0 ^ 2 + e2 ^ 2) := by ring
    linarith
  have p01 : D / 2 ≤ e0 ^ 2 + e1 ^ 2 := by
    have := sq_nonneg (e0 + e1)
    have : (e0 - e1) ^ 2 + (e0 + e1) ^ 2 = 2 * (e0 ^ 2 + e1 ^ 2) := by ring
    linarith
  have q1 := mul_le_mul_of_nonneg_left p12 hx
  have q2 := mul_le_mul_of_nonneg_left p02 hy
  have q3 := mul_le_mul_of_nonneg_left p01 hz
  have e : D / 2 = x * (D / 2) + y * (D / 2) + z * (D / 2) := by
    rw [← add_mul, ← add_mul, hw, one_mul]
  linarith

theorem core (a b c μ ν x y z : ℝ) (h1 : (a - b) ^ 2 ≤ (a - c) ^ 2)
    (h2 : (a - b) ^ 2 ≤ (b - c) ^ 2) (hw : x + y + z = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (a - b) ^ 2 / 2 ≤
      (a - μ - (ν - μ) * x) ^ 2 + (b - μ - (ν - μ) * y) ^ 2 + (c - μ - (ν - μ) * z) ^ 2 +
      2 * (ν - μ) ^ 2 * (x * y + x * z + y * z) := by
  have := core2 (a - μ) (b - μ) (c - μ) (ν - μ) x y z ((a - b) ^ 2)
    (le_of_eq (by ring)) (by rw [show a - μ - (c - μ) = a - c by ring]; exact h1)
    (by rw [show b - μ - (c - μ) = b - c by ring]; exact h2) hw hx hy hz
  exact this

end OMA.X_mo_287928

open OMA.S_mo_287928 OMA.X_mo_287928

theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
  intro A hA σ
  simp only
  intro h1 h2
  refine ⟨?_, fun μ ν w hw => ?_⟩
  · rw [expand]; simp; ring
  · rw [expand]
    have hw' : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
      simpa [Fin.sum_univ_three] using hw
    have := core (hA.eigenvalues (σ 0)) (hA.eigenvalues (σ 1)) (hA.eigenvalues (σ 2)) μ ν
      (w 0 ^ 2) (w 1 ^ 2) (w 2 ^ 2) h1 h2 hw' (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    have e : w 0 ^ 2 * w 1 ^ 2 + w 0 ^ 2 * w 2 ^ 2 + w 1 ^ 2 * w 2 ^ 2 =
        w 0 ^ 2 * w 1 ^ 2 + w 0 ^ 2 * w 2 ^ 2 + w 1 ^ 2 * w 2 ^ 2 := rfl
    linarith
