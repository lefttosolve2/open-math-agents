import OMAStatements.S_mo_474121
import Mathlib

open Set OMA.S_mo_474121

private noncomputable def p (k : Fin 4) (i : Fin 2) : ℝ :=
  match k.val, i.val with
  | 0, 0 | 1, 1 => 1
  | 2, 0 | 3, 1 => -1
  | _, _ => 0

private theorem rect (a : Fin 2 → ℝ) :
    levelTwo p a = ![![0, a 0 * a 1], ![-(a 0 * a 1), 0]] := by
  have h02 : (0 : Fin 4) < 2 := by decide
  have h03 : (0 : Fin 4) < 3 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have h32 : ¬ (3 : Fin 4) < 2 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [levelTwo, p, Finset.sum_filter, Fin.sum_univ_four,
      h02, h03, h12, h13, h23, h32, h20, h30]
  all_goals ring

theorem OMA.solution : type_of% @OMA.S_mo_474121.main := by
  constructor
  · intro d q
    let L : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun a => (WithLp.equiv 2 _).symm (fun i => a i * q i)
        map_add' := fun a b => by ext i; simp [add_mul]
        map_smul' := fun r a => by ext i; simp [mul_assoc] }
    constructor
    · refine ⟨convex_univ, ?_⟩
      intro x _ y _ r s hr hs _
      change (∑ i, |levelOne q (r • x + s • y) i|) ≤
        r * (∑ i, |levelOne q x i|) + s * (∑ i, |levelOne q y i|)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      change |(r * x i + s * y i) * q i| ≤ r * |x i * q i| + s * |y i * q i|
      rw [add_mul, mul_assoc, mul_assoc]
      simpa [abs_mul, abs_of_nonneg hr, abs_of_nonneg hs] using
        (abs_add_le (r * (x i * q i)) (s * (y i * q i)))
    · have hnorm (a : Fin d → ℝ) : Real.sqrt (oneNormSq (levelOne q a)) = ‖L a‖ := by
        rw [EuclideanSpace.norm_eq]
        simp [L, oneNormSq, levelOne, Real.norm_eq_abs, ← abs_mul, sq_abs]
      simp_rw [hnorm]
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ r s hr hs _
      change ‖L (r • x + s • y)‖ ≤ r * ‖L x‖ + s * ‖L y‖
      rw [map_add, map_smul, map_smul]
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hs] using
        (norm_add_le (r • L x) (s • L y))
  · refine ⟨p, ?_, ?_⟩
    · intro h
      have hh := h.2 (x := (![1, 0] : Fin 2 → ℝ)) (y := ![0, 1]) (mem_univ _) (mem_univ _)
        (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
      norm_num [rect, Fin.sum_univ_two] at hh
    · intro h
      have hh := h.2 (x := (![1, 0] : Fin 2 → ℝ)) (y := ![0, 1]) (mem_univ _) (mem_univ _)
        (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
      norm_num [rect, twoNormSq, Fin.sum_univ_two] at hh
      exact (not_le_of_gt (by positivity : 0 < Real.sqrt 8)) hh
