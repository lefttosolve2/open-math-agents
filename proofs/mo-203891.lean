import OMAStatements.S_mo_203891
import Mathlib

lemma OMA.aux_ineq_203891 (A B : ℝ) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    (A ^ 2 + B + A) ^ 2 ≤ 9 * ((1 + A) ^ 2 * (4 * A * B + A ^ 2 + B)) := by
  have h1 : (A ^ 2 + B + A) ^ 2 ≤ 3 * (A ^ 4 + B ^ 2 + A ^ 2) := by
    nlinarith [sq_nonneg (A ^ 2 - B), sq_nonneg (A ^ 2 - A), sq_nonneg (B - A)]
  have h2 : A ^ 4 ≤ A ^ 2 := by
    have hA2 : A ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg A]
  have h3 : B ^ 2 ≤ B := by nlinarith
  have h5 : 0 ≤ 4 * A * B + A ^ 2 + B := by positivity
  have h6 : 1 ≤ (1 + A) ^ 2 := by nlinarith
  have h7 : A ^ 2 + B ≤ 4 * A * B + A ^ 2 + B := by nlinarith [mul_nonneg hA0 hB0]
  have h4 : A ^ 2 + B ≤ (1 + A) ^ 2 * (4 * A * B + A ^ 2 + B) := by
    nlinarith
  nlinarith [sq_nonneg A]

theorem OMA.solution : type_of% @OMA.S_mo_203891.main := by
  intro s t hs ht ht0
  have hb : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have ha : 0 ≤ ‖s‖ := norm_nonneg s
  have e1 : deriv (fun w : ℂ => w ^ 2) s = 2 * s := by simp
  have e2 : deriv (fun _ : ℂ => t) s = 0 := by simp
  have e3 : deriv (id : ℂ → ℂ) s = 1 := by simp
  have n1 : ‖s ^ 2 * 0 - t * (2 * s)‖ ^ 2 = 4 * ‖s‖ ^ 2 * ‖t‖ ^ 2 := by
    have : s ^ 2 * 0 - t * (2 * s) = -(2 * s * t) := by ring
    rw [this, norm_neg, norm_mul, norm_mul, Complex.norm_two]
    ring
  have n2 : ‖s ^ 2 * 1 - s * (2 * s)‖ ^ 2 = (‖s‖ ^ 2) ^ 2 := by
    have : s ^ 2 * 1 - s * (2 * s) = -(s ^ 2) := by ring
    rw [this, norm_neg, norm_pow]
  have n3 : ‖t * 1 - s * 0‖ ^ 2 = ‖t‖ ^ 2 := by
    have : t * 1 - s * 0 = t := by ring
    rw [this]
  have n4 : ‖s ^ 2‖ ^ 2 = (‖s‖ ^ 2) ^ 2 := by
    rw [norm_pow]
  simp only [OMA.S_mo_203891.stretch, e1, e2, e3, id, n1, n2, n3, n4]
  have hA0 : 0 ≤ ‖s‖ ^ 2 := by positivity
  have hA1 : ‖s‖ ^ 2 ≤ 1 := by nlinarith
  have hB0 : 0 < ‖t‖ ^ 2 := by positivity
  have hB1 : ‖t‖ ^ 2 ≤ 1 := by nlinarith
  have key := OMA.aux_ineq_203891 (‖s‖ ^ 2) (‖t‖ ^ 2) hA0 hA1 hB0.le hB1
  have hD : 0 < ((‖s‖ ^ 2) ^ 2 + ‖t‖ ^ 2 + ‖s‖ ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hD]
  nlinarith [key]
