import OMAStatements.S_mo_182053

namespace OMA.P_mo_182053

open OMA.S_mo_182053

theorem solution : type_of% @OMA.S_mo_182053.main := by
  rintro ⟨A, hA⟩
  let p : Event := ![0, 0, 0, 0]
  let r : Event := ![2, 1, 0, 0]
  let q : Event := ![4, 0, 0, 0]
  have hpr_int : interval p r = 3 := by
    simp [interval, p, r]
    norm_num
  have hrq_int : interval r q = 3 := by
    simp [interval, r, q]
    norm_num
  have hpq_int : interval p q = 16 := by
    simp [interval, p, q]
    norm_num
  have hpr_lub := hA p r (by simp [p, r]) (by linarith)
  have hrq_lub := hA r q (by simp [r, q]; norm_num) (by linarith)
  have hpq_lub := hA p q (by simp [p, q]) (by linarith)
  rw [hpr_int] at hpr_lub
  rw [hrq_int] at hrq_lub
  rw [hpq_int] at hpq_lub
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt16] at hpq_lub
  have hbound : 4 ≤ 2 * Real.sqrt 3 := by
    refine hpq_lub.2 ?_
    rintro _ ⟨f, hfA, rfl⟩
    have h1 : |f r - f p| ≤ Real.sqrt 3 := hpr_lub.1 ⟨f, hfA, rfl⟩
    have h2 : |f q - f r| ≤ Real.sqrt 3 := hrq_lub.1 ⟨f, hfA, rfl⟩
    have htri : |f q - f p| ≤ |f q - f r| + |f r - f p| := by
      have heq : f q - f p = (f q - f r) + (f r - f p) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  have hsq : (4 : ℝ) ^ 2 ≤ (2 * Real.sqrt 3) ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

end OMA.P_mo_182053

theorem OMA.solution : type_of% @OMA.S_mo_182053.main :=
  OMA.P_mo_182053.solution
