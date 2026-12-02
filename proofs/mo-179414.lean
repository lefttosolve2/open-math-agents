import OMAStatements.S_mo_179414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  open OMA.S_mo_179414 Quaternion in
  intro b c d h
  have hq : q b c d * q b c d = -1 := by
    apply QuaternionAlgebra.ext
    · rw [Quaternion.re_mul]
      simp [q]
      nlinarith only [h]
    · rw [Quaternion.imI_mul]
      simp [q,mul_comm]
    · rw [Quaternion.imJ_mul]
      simp [q,mul_comm]
    · rw [Quaternion.imK_mul]
      simp [q,mul_comm]
  let Q (z : ℂ) : Quaternion ℝ := ⟨z.re,z.im*b,z.im*c,z.im*d⟩
  have hf (z : ℂ) : φ b c d z = Q z := by
    apply QuaternionAlgebra.ext
    · change z.re + z.im*0 = z.re
      ring
    · change 0 + z.im*b = z.im*b
      ring
    · change 0 + z.im*c = z.im*c
      ring
    · change 0 + z.im*d = z.im*d
      ring
  refine ⟨hq,?_,?_,?_⟩
  · intro z w
    simp only [hf]
    apply QuaternionAlgebra.ext
    · change (z*w).re = (Q z * Q w).re
      rw [Quaternion.re_mul,Complex.mul_re]
      dsimp only [Q]
      linear_combination z.im * w.im * h
    · change (z*w).im * b = (Q z * Q w).imI
      rw [Quaternion.imI_mul,Complex.mul_im]
      dsimp only [Q]
      ring
    · change (z*w).im * c = (Q z * Q w).imJ
      rw [Quaternion.imJ_mul,Complex.mul_im]
      dsimp only [Q]
      ring
    · change (z*w).im * d = (Q z * Q w).imK
      rw [Quaternion.imK_mul,Complex.mul_im]
      dsimp only [Q]
      ring
  · rw [hf]
    apply QuaternionAlgebra.ext
    · rfl
    · change 0 * b = (0 : ℝ)
      simp
    · change 0 * c = (0 : ℝ)
      simp
    · change 0 * d = (0 : ℝ)
      simp
  · intro z hz
    have zn : z.re ^ 2 + z.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply,pow_two,hz] using Complex.normSq_eq_norm_sq z
    rw [hf,Quaternion.normSq_def']
    dsimp only [Q]
    linear_combination z.im^2 * h + zn
