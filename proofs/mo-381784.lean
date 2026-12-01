import OMAStatements.S_mo_381784

open OMA.S_mo_381784 in
theorem OMA.solution : type_of% @OMA.S_mo_381784.main := by
  intro a b ha hb h1 h2 h3 hab hb1 ha1 t
  have p1 : 0 < a + b + 1 := by linarith
  have p2 : 0 < -a + b + 1 := by linarith
  have p3 : 0 < a - b + 1 := by linarith
  have p4 : 0 < a + b - 1 := by linarith
  have hT : 0 ≤ 3 * (a + b + 1) * (-a + b + 1) * (a - b + 1) * (a + b - 1) := by
    have := mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 3) p1) p2) p3) p4
    exact this.le
  have ht : t ^ 2 = 3 * (a + b + 1) * (-a + b + 1) * (a - b + 1) * (a + b - 1) :=
    Real.sq_sqrt hT
  clear_value t
  -- the cubic factor is negative on triangles (Ravi substitution)
  have hcub : a ^ 3 - a ^ 2 * b - a ^ 2 - a * b ^ 2 - a * b - a + b ^ 3 - b ^ 2 - b + 1 < 0 := by
    have hx : 0 < (1 + b - a) / 2 := by linarith
    have hy : 0 < (1 + a - b) / 2 := by linarith
    have hz : 0 < (a + b - 1) / 2 := by linarith
    have e : a ^ 3 - a ^ 2 * b - a ^ 2 - a * b ^ 2 - a * b - a + b ^ 3 - b ^ 2 - b + 1 =
        -(3 * (((1 + b - a) / 2) ^ 2 * ((1 + a - b) / 2) + ((1 + b - a) / 2) ^ 2 * ((a + b - 1) / 2)
          + ((1 + b - a) / 2) * ((1 + a - b) / 2) ^ 2 + ((1 + b - a) / 2) * ((a + b - 1) / 2) ^ 2
          + ((1 + a - b) / 2) ^ 2 * ((a + b - 1) / 2) + ((1 + a - b) / 2) * ((a + b - 1) / 2) ^ 2)
          + 14 * ((1 + b - a) / 2) * ((1 + a - b) / 2) * ((a + b - 1) / 2)) := by ring
    rw [e]
    have : 0 < 3 * (((1 + b - a) / 2) ^ 2 * ((1 + a - b) / 2) + ((1 + b - a) / 2) ^ 2 * ((a + b - 1) / 2)
          + ((1 + b - a) / 2) * ((1 + a - b) / 2) ^ 2 + ((1 + b - a) / 2) * ((a + b - 1) / 2) ^ 2
          + ((1 + a - b) / 2) ^ 2 * ((a + b - 1) / 2) + ((1 + a - b) / 2) * ((a + b - 1) / 2) ^ 2)
          + 14 * ((1 + b - a) / 2) * ((1 + a - b) / 2) * ((a + b - 1) / 2) := by positivity
    linarith
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.2 ha1
  have hb1' : b - 1 ≠ 0 := sub_ne_zero.2 hb1
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  refine ⟨?_, -3 * (a - 1) * (b - 1) * (a + b + 1) * (a - b) *
      (a ^ 3 - a ^ 2 * b - a ^ 2 - a * b ^ 2 - a * b - a + b ^ 3 - b ^ 2 - b + 1),
    (b - 1) * (a - b - 1) * (a ^ 2 - b ^ 2 - b - 1) * (a ^ 2 - b ^ 2 + b - 1) *
      (a ^ 3 + a ^ 2 * b + a ^ 2 - a * b ^ 2 - a * b - a - b ^ 3 + b ^ 2 + b - 1),
    -(a - 1) * (a - b + 1) * (a ^ 2 - a - b ^ 2 + 1) * (a ^ 2 + a - b ^ 2 + 1) *
      (a ^ 3 + a ^ 2 * b - a ^ 2 - a * b ^ 2 + a * b - a - b ^ 3 - b ^ 2 + b + 1),
    (a - b) * (a + b - 1) * (a ^ 2 - a * b + b ^ 2 - 1) * (a ^ 2 + a * b + b ^ 2 - 1) *
      (a ^ 3 - a ^ 2 * b + a ^ 2 - a * b ^ 2 + a * b - a + b ^ 3 + b ^ 2 - b - 1),
    ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;>
      (simp only [reflectedConcurrent, x79, sideExpr]; ring)
  · have : (-3 : ℝ) * (a - 1) * (b - 1) * (a + b + 1) * (a - b) *
        (a ^ 3 - a ^ 2 * b - a ^ 2 - a * b ^ 2 - a * b - a + b ^ 3 - b ^ 2 - b + 1) ≠ 0 := by
      have := hcub.ne
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha1') hb1') p1.ne') hab') this
    exact this
  · simp only [onCircle]; ring
  · simp only [onCircle, x79, sideExpr]; ring
  · simp only [onCircle, fermat, fermatCoord]
    linear_combination
      ((-3 * (a - 1) * (b - 1) * (a + b + 1) * (a - b) *
        (a ^ 3 - a ^ 2 * b - a ^ 2 - a * b ^ 2 - a * b - a + b ^ 3 - b ^ 2 - b + 1)) / 3 *
        (a ^ 6 - a ^ 4 * b ^ 2 - a ^ 4 - a ^ 2 * b ^ 4 + 3 * a ^ 2 * b ^ 2 - a ^ 2 + b ^ 6 - b ^ 4 - b ^ 2 + 1)) * ht
  · simp only [onCircle, fermat, fermatCoord]
    linear_combination
      ((-3 * (a - 1) * (b - 1) * (a + b + 1) * (a - b) *
        (a ^ 3 - a ^ 2 * b - a ^ 2 - a * b ^ 2 - a * b - a + b ^ 3 - b ^ 2 - b + 1)) / 3 *
        (a ^ 6 - a ^ 4 * b ^ 2 - a ^ 4 - a ^ 2 * b ^ 4 + 3 * a ^ 2 * b ^ 2 - a ^ 2 + b ^ 6 - b ^ 4 - b ^ 2 + 1)) * ht
