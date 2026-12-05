import OMAStatements.S_mo_182053
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182053.main := by
  rintro ⟨A, hA⟩
  have hpq : OMA.S_mo_182053.interval ![0, 0, 0, 0] ![2, 1, 0, 0] = 3 := by
    simp [OMA.S_mo_182053.interval]
    norm_num
  have hqr : OMA.S_mo_182053.interval ![2, 1, 0, 0] ![4, 0, 0, 0] = 3 := by
    simp [OMA.S_mo_182053.interval]
    norm_num
  have hpr : OMA.S_mo_182053.interval ![0, 0, 0, 0] ![4, 0, 0, 0] = 16 := by
    simp [OMA.S_mo_182053.interval]
    norm_num
  have h1 := hA ![0, 0, 0, 0] ![2, 1, 0, 0] (by norm_num) (by rw [hpq]; norm_num)
  have h2 := hA ![2, 1, 0, 0] ![4, 0, 0, 0] (by norm_num) (by rw [hqr]; norm_num)
  have h3 := hA ![0, 0, 0, 0] ![4, 0, 0, 0] (by norm_num) (by rw [hpr]; norm_num)
  rw [hpq] at h1
  rw [hqr] at h2
  rw [hpr] at h3
  have hub : Real.sqrt 16 ≤ 2 * Real.sqrt 3 := by
    apply h3.2
    rintro _ ⟨f, hf, rfl⟩
    have a1 : |f ![2, 1, 0, 0] - f ![0, 0, 0, 0]| ≤ Real.sqrt 3 :=
      h1.1 (Set.mem_image_of_mem _ hf)
    have a2 : |f ![4, 0, 0, 0] - f ![2, 1, 0, 0]| ≤ Real.sqrt 3 :=
      h2.1 (Set.mem_image_of_mem _ hf)
    have a3 := abs_sub_le (f ![4, 0, 0, 0]) (f ![2, 1, 0, 0]) (f ![0, 0, 0, 0])
    show |f ![4, 0, 0, 0] - f ![0, 0, 0, 0]| ≤ 2 * Real.sqrt 3
    linarith
  have s16 := Real.sq_sqrt (show (0 : ℝ) ≤ 16 by norm_num)
  have s3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have n16 := Real.sqrt_nonneg 16
  have n3 := Real.sqrt_nonneg 3
  nlinarith [mul_le_mul hub hub n16 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3)]
