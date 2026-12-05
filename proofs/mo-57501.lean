import OMAStatements.S_mo_57501

namespace OMA.P_mo_57501

open OMA.S_mo_57501

theorem solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h1, _, h3⟩
  have hn1_re : (-1 : Quaternion ℚ).re = -1 := rfl
  have hn1_i : (-1 : Quaternion ℚ).imI = 0 := rfl
  have hn1_j : (-1 : Quaternion ℚ).imJ = 0 := rfl
  have hn1_k : (-1 : Quaternion ℚ).imK = 0 := rfl
  have hqi2 : qi * qi = -1 := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · rw [Quaternion.re_mul, hn1_re]; simp [qi]
    · rw [Quaternion.imI_mul, hn1_i]; simp [qi]
    · rw [Quaternion.imJ_mul, hn1_j]; simp [qi]
    · rw [Quaternion.imK_mul, hn1_k]; simp [qi]
  have hq : q = -1 := by
    simpa [one_mul, hqi2] using h3
  rw [hq] at h1
  have hqj2 : qj * qj = -1 := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · rw [Quaternion.re_mul, hn1_re]; simp [qj]
    · rw [Quaternion.imI_mul, hn1_i]; simp [qj]
    · rw [Quaternion.imJ_mul, hn1_j]; simp [qj]
    · rw [Quaternion.imK_mul, hn1_k]; simp [qj]
  let qk : Quaternion ℚ := ⟨0, 0, 0, -1⟩
  have hqji : qj * qi = qk := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · rw [Quaternion.re_mul]; simp [qi, qj, qk]
    · rw [Quaternion.imI_mul]; simp [qi, qj, qk]
    · rw [Quaternion.imJ_mul]; simp [qi, qj, qk]
    · rw [Quaternion.imK_mul]; simp [qi, qj, qk]
  have hqk2 : qk * qk = -1 := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · rw [Quaternion.re_mul, hn1_re]; simp [qk]
    · rw [Quaternion.imI_mul, hn1_i]; simp [qk]
    · rw [Quaternion.imJ_mul, hn1_j]; simp [qk]
    · rw [Quaternion.imK_mul, hn1_k]; simp [qk]
  rw [hqj2, hqji, hqk2] at h1
  have hre := congrArg QuaternionAlgebra.re h1
  rw [Quaternion.re_mul, hn1_re, hn1_i, hn1_j, hn1_k] at hre
  norm_num at hre

end OMA.P_mo_57501

theorem OMA.solution : type_of% @OMA.S_mo_57501.main :=
  OMA.P_mo_57501.solution
