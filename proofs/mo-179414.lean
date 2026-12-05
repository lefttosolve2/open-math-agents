import OMAStatements.S_mo_179414
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.P_mo_179414

open OMA.S_mo_179414

theorem solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d hbcd
  have hq : q b c d * q b c d = -1 := by
    apply Quaternion.ext
    · rw [Quaternion.re_mul]; change 0 * 0 - b * b - c * c - d * d = -1; nlinarith
    · rw [Quaternion.imI_mul]; change 0 * b + b * 0 + c * d - d * c = -0; nlinarith
    · rw [Quaternion.imJ_mul]; change 0 * c - b * d + c * 0 + d * b = -0; nlinarith
    · rw [Quaternion.imK_mul]; change 0 * d + b * c - c * b + d * 0 = -0; nlinarith
  have hφ_re : ∀ z : ℂ, (φ b c d z).re = z.re := fun z => by
    change z.re + z.im * 0 = z.re; linarith
  have hφ_i : ∀ z : ℂ, (φ b c d z).imI = z.im * b := fun z => by
    change 0 + z.im * b = z.im * b; linarith
  have hφ_j : ∀ z : ℂ, (φ b c d z).imJ = z.im * c := fun z => by
    change 0 + z.im * c = z.im * c; linarith
  have hφ_k : ∀ z : ℂ, (φ b c d z).imK = z.im * d := fun z => by
    change 0 + z.im * d = z.im * d; linarith
  refine ⟨hq, ?_, ?_, ?_⟩
  · intro z w
    apply Quaternion.ext
    · rw [Quaternion.re_mul, hφ_re, hφ_re, hφ_re, hφ_i, hφ_i, hφ_j, hφ_j, hφ_k, hφ_k,
        Complex.mul_re]
      have hmul : z.im * b * (w.im * b) + z.im * c * (w.im * c) + z.im * d * (w.im * d) =
          z.im * w.im * (b ^ 2 + c ^ 2 + d ^ 2) := by ring
      rw [hbcd, mul_one] at hmul
      linarith
    · rw [Quaternion.imI_mul, hφ_i, hφ_re, hφ_re, hφ_i, hφ_i, hφ_j, hφ_j, hφ_k, hφ_k,
        Complex.mul_im]
      nlinarith
    · rw [Quaternion.imJ_mul, hφ_j, hφ_re, hφ_re, hφ_i, hφ_i, hφ_j, hφ_j, hφ_k, hφ_k,
        Complex.mul_im]
      nlinarith
    · rw [Quaternion.imK_mul, hφ_k, hφ_re, hφ_re, hφ_i, hφ_i, hφ_j, hφ_j, hφ_k, hφ_k,
        Complex.mul_im]
      nlinarith
  · apply Quaternion.ext
    · rw [hφ_re]; change (1 : ℂ).re = 1; simp
    · rw [hφ_i]; change (1 : ℂ).im * b = 0; simp
    · rw [hφ_j]; change (1 : ℂ).im * c = 0; simp
    · rw [hφ_k]; change (1 : ℂ).im * d = 0; simp
  · intro z hz
    have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h1 := Complex.sq_norm z
      rw [hz, one_pow, Complex.normSq_apply] at h1
      linarith
    rw [Quaternion.normSq_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, hφ_re, hφ_i, hφ_j, hφ_k]
    have hnorm : z.re * z.re - z.im * b * -(z.im * b) - z.im * c * -(z.im * c) -
        z.im * d * -(z.im * d) = z.re ^ 2 + z.im ^ 2 * (b ^ 2 + c ^ 2 + d ^ 2) := by ring
    rw [hbcd, mul_one] at hnorm
    linarith

end OMA.P_mo_179414

theorem OMA.solution : type_of% @OMA.S_mo_179414.main :=
  OMA.P_mo_179414.solution
