import OMAStatements.S_mo_182053
import Mathlib

/-!
Reverse triangle inequality of Minkowski space against the ordinary triangle inequality.
With p = 0, r = (1, 1/2, 0, 0), q = (2, 0, 0, 0): interval p q = 4, interval p r = interval r q = 3/4.
Every f in A has |f q - f p| <= |f q - f r| + |f r - f p| <= 2 sqrt(3/4) < 2 = sqrt 4,
contradicting that sqrt 4 is the least upper bound at (p, q).
-/

theorem OMA.solution : type_of% @OMA.S_mo_182053.main := by
  rintro ⟨A, hA⟩
  have h1 : OMA.S_mo_182053.interval ![0, 0, 0, 0] ![1, 1/2, 0, 0] = 3/4 := by
    show ((1:ℝ) - 0) ^ 2 - ((1/2:ℝ) - 0) ^ 2 - ((0:ℝ) - 0) ^ 2 - ((0:ℝ) - 0) ^ 2 = 3/4
    norm_num
  have h2 : OMA.S_mo_182053.interval ![1, 1/2, 0, 0] ![2, 0, 0, 0] = 3/4 := by
    show ((2:ℝ) - 1) ^ 2 - ((0:ℝ) - 1/2) ^ 2 - ((0:ℝ) - 0) ^ 2 - ((0:ℝ) - 0) ^ 2 = 3/4
    norm_num
  have h3 : OMA.S_mo_182053.interval ![0, 0, 0, 0] ![2, 0, 0, 0] = 4 := by
    show ((2:ℝ) - 0) ^ 2 - ((0:ℝ) - 0) ^ 2 - ((0:ℝ) - 0) ^ 2 - ((0:ℝ) - 0) ^ 2 = 4
    norm_num
  have hpr := hA ![0, 0, 0, 0] ![1, 1/2, 0, 0] (by norm_num) (by rw [h1]; norm_num)
  have hrq := hA ![1, 1/2, 0, 0] ![2, 0, 0, 0] (by norm_num) (by rw [h2]; norm_num)
  have hpq := hA ![0, 0, 0, 0] ![2, 0, 0, 0] (by norm_num) (by rw [h3]; norm_num)
  rw [h1] at hpr
  rw [h2] at hrq
  rw [h3] at hpq
  have key := hpq.2 (show 2 * Real.sqrt (3/4) ∈ upperBounds _ by
    rintro _ ⟨f, hf, rfl⟩
    have a := hpr.1 (Set.mem_image_of_mem _ hf)
    have b := hrq.1 (Set.mem_image_of_mem _ hf)
    have c := abs_sub_le (f ![2, 0, 0, 0]) (f ![1, 1/2, 0, 0]) (f ![0, 0, 0, 0])
    simp only at a b c ⊢
    linarith)
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have s34 : Real.sqrt (3/4) < 1 := (Real.sqrt_lt' one_pos).2 (by norm_num)
  linarith
