import OMAStatements.S_mse_4655227
import Mathlib

namespace OMA4655227

open Real

def b : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | (k + 2) => 2 * b (k + 1) - 9 * b k

theorem cos_rec (θ : ℝ) (k : ℕ) :
    cos (((k + 2 : ℕ) : ℝ) * θ) = 2 * cos θ * cos (((k + 1 : ℕ) : ℝ) * θ) - cos ((k : ℝ) * θ) := by
  have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have h2 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  rw [h1, h2, cos_add, cos_sub]
  ring

theorem cos_b (θ : ℝ) (hθ : cos θ = 1 / 3) :
    ∀ k : ℕ, cos ((k : ℝ) * θ) = b k / 3 ^ k ∧ cos (((k + 1 : ℕ) : ℝ) * θ) = b (k + 1) / 3 ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp [b, hθ]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [cos_rec, ih.2, hθ]
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring] at *
    rw [ih.1]
    simp only [b]
    push_cast
    field_simp
    ring

theorem not_dvd : ∀ k : ℕ, ¬ (3 : ℤ) ∣ b (k + 1) ∧ ¬ (3 : ℤ) ∣ b (k + 2) := by
  intro k
  induction k with
  | zero => simp only [b]; decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e : b (k + 3) = 2 * b (k + 2) - 9 * b (k + 1) := rfl
    rw [e]
    intro h
    apply ih.2
    omega

end OMA4655227

open Real in
theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  have hc : cos (arccos (1 / 3)) = 1 / 3 := cos_arccos (by norm_num) (by norm_num)
  have h0 : 0 ≤ arccos (1 / 3) := arccos_nonneg _
  have hpi : arccos (1 / 3) ≤ π := arccos_le_pi _
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) h
    rw [hc, cos_pi_div_three] at this
    norm_num at this
  · by_contra h
    push Not at h
    have := cos_le_cos_of_nonneg_of_le_pi (by positivity) hpi h
    rw [hc] at this
    have h2 : cos (2 * π / 5) = 2 * cos (π / 5) ^ 2 - 1 := by
      rw [← cos_two_mul]; ring_nf
    rw [h2, cos_pi_div_five] at this
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5' : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  · intro n hn
    rcases n with _ | m
    · simp at hn
    · have hcos := (OMA4655227.cos_b (arccos (1 / 3)) hc (m + 1)).1
      rw [hn, cos_two_pi] at hcos
      have h3 : ((OMA4655227.b (m + 1) : ℤ) : ℝ) = 3 ^ (m + 1) := by
        have hp : (3 : ℝ) ^ (m + 1) ≠ 0 := by positivity
        field_simp at hcos
        linarith
      have h3' : OMA4655227.b (m + 1) = 3 ^ (m + 1) := by exact_mod_cast h3
      apply (OMA4655227.not_dvd m).1
      rw [h3', pow_succ]
      exact dvd_mul_left 3 _
