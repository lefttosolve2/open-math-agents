import OMAStatements.S_mo_203891
open OMA.S_mo_203891
namespace OMAAux_S_mo_203891

theorem main_aux : ∀ s t : ℂ, ‖s‖ ≤ 1 → ‖t‖ ≤ 1 → t ≠ 0 →
  (1/9 : ℝ) ≤ stretch (fun w => w^2) (fun _ => t) id s  := by
  intro s t _ ht ht0
  have hx : deriv (fun w : ℂ => w^2) s = 2 * s := by simp
  have hy : deriv (fun _ : ℂ => t) s = 0 := by simp
  have hz : deriv (id : ℂ → ℂ) s = 1 := by simp
  unfold stretch
  rw [hx, hy, hz]
  simp only [id, mul_zero, mul_one, zero_sub, sub_zero]
  rw [show s^2 - s * (2*s) = -s^2 by ring]
  simp only [norm_neg, norm_mul, norm_pow, Complex.norm_ofNat]
  have bpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have a0 : 0 ≤ ‖s‖ := norm_nonneg s
  generalize ‖s‖ = a at *
  generalize ‖t‖ = b at *
  have hden : 0 < ((a^2)^2 + b^2 + a^2)^2 := by positivity
  rw [le_div_iff₀ hden]
  have e : (a^2)^2 + b^2 + a^2 = a^2 * (1 + a^2) + b^2 := by ring
  rw [e]
  have h1 : (a^2 * (1 + a^2) + b^2)^2 ≤ 2 * (a^2 * (1+a^2))^2 + 2 * (b^2)^2 := by
    nlinarith [sq_nonneg (a^2*(1+a^2) - b^2)]
  have hb1 : b^2 ≤ 1 := by nlinarith
  have h2 : (b^2)^2 ≤ b^2 := by nlinarith [sq_nonneg b]
  have h3 : b^2 ≤ (1+a^2)^2 * b^2 := by
    have : 1 ≤ (1+a^2)^2 := by nlinarith [sq_nonneg a]
    nlinarith [sq_nonneg b]
  have h4 : 0 ≤ (1+a^2)^2 * (b^2 * a^2) := by positivity
  have h5 : 0 ≤ (1+a^2)^2 * (a^2)^2 := by positivity
  nlinarith
end OMAAux_S_mo_203891

theorem OMA.solution : type_of% @OMA.S_mo_203891.main := by exact @OMAAux_S_mo_203891.main_aux
