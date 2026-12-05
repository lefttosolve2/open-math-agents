import OMAStatements.S_mo_203891
import Mathlib

/-!
With x = w^2, y = t, z = w the three wedge terms have norms 2|t||s|, |s|^2, |t|, so with
A = |s|^2 in [0,1] and B = |t|^2 in (0,1] the claim reads
(A^2 + B + A)^2 ≤ 9 (1+A)^2 (4AB + A^2 + B), which follows from
(A(1+A)+B)^2 ≤ 2A^2(1+A)^2 + 2B^2 and B^2 ≤ B ≤ (1+A)^2 B.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203891.main := by
  intro s t _ ht ht0
  have h1 : deriv (fun w : ℂ => w ^ 2) s = 2 * s := by
    rw [(hasDerivAt_pow 2 s).deriv]
    norm_num
  have h2 : deriv (fun _ : ℂ => t) s = 0 := deriv_const s t
  have h3 : deriv (id : ℂ → ℂ) s = 1 := deriv_id s
  have e1 : ‖s ^ 2 * 0 - t * (2 * s)‖ = 2 * ‖t‖ * ‖s‖ := by
    rw [show s ^ 2 * 0 - t * (2 * s) = -((2 : ℂ) * t * s) by ring, norm_neg, norm_mul, norm_mul,
      Complex.norm_two]
  have e2 : ‖s ^ 2 * 1 - s * (2 * s)‖ = ‖s‖ ^ 2 := by
    rw [show s ^ 2 * 1 - s * (2 * s) = -(s ^ 2) by ring, norm_neg, norm_pow]
  have e3 : ‖t * 1 - s * 0‖ = ‖t‖ := by
    rw [mul_one, mul_zero, sub_zero]
  show (1 / 9 : ℝ) ≤ (1 + ‖s‖ ^ 2) ^ 2 * (‖s ^ 2 * deriv (fun _ => t) s - t * deriv (fun w => w ^ 2) s‖ ^ 2 +
    ‖s ^ 2 * deriv id s - s * deriv (fun w => w ^ 2) s‖ ^ 2 +
    ‖t * deriv id s - s * deriv (fun _ => t) s‖ ^ 2) / (‖s ^ 2‖ ^ 2 + ‖t‖ ^ 2 + ‖s‖ ^ 2) ^ 2
  rw [h1, h2, h3, e1, e2, e3, norm_pow]
  have hb : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hpos : 0 < ((‖s‖ ^ 2) ^ 2 + ‖t‖ ^ 2 + ‖s‖ ^ 2) ^ 2 :=
    pow_pos (by linarith [pow_pos hb 2, sq_nonneg (‖s‖ ^ 2), sq_nonneg ‖s‖]) 2
  rw [le_div_iff₀ hpos]
  have p1 := sq_nonneg (‖s‖ ^ 2 * (1 + ‖s‖ ^ 2) - ‖t‖ ^ 2)
  have p2 : 0 ≤ ‖t‖ ^ 2 * (1 - ‖t‖ ^ 2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_one₀ hb.le ht))
  have p3 : 0 ≤ ‖t‖ ^ 2 * (2 * ‖s‖ ^ 2 + (‖s‖ ^ 2) ^ 2) := by positivity
  have p4 : 0 ≤ (1 + ‖s‖ ^ 2) ^ 2 * (‖s‖ ^ 2) ^ 2 := by positivity
  have p5 : 0 ≤ (1 + ‖s‖ ^ 2) ^ 2 * ‖t‖ ^ 2 := by positivity
  have p6 : 0 ≤ (1 + ‖s‖ ^ 2) ^ 2 * (‖s‖ ^ 2 * ‖t‖ ^ 2) := by positivity
  nlinarith [p1, p2, p3, p4, p5, p6]
