import OMAReductions.R_Irrational_irrational_e_plus_pi_R1
import Mathlib

/-!
A rational number with denominator b cannot be approximated by p / q with a nonzero error below
1 / (q * (b + 1)): after clearing the denominator the error becomes a nonzero integer of absolute
value below 1.
-/

namespace EPlusPiCriterion

theorem irrational_of_approx (x : ℝ)
    (h : ∀ n : ℕ, ∃ (p : ℤ) (q : ℕ),
      0 < |(q : ℝ) * x - (p : ℝ)| ∧ |(q : ℝ) * x - (p : ℝ)| < ((n : ℝ) + 1)⁻¹) :
    Irrational x := by
  rintro ⟨r, hr⟩
  obtain ⟨p, q, hpos, hlt⟩ := h r.den
  have hb : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hx : x * r.den = r.num := by
    rw [← hr]
    exact_mod_cast Rat.mul_den_eq_num r
  have hz : (((q : ℤ) * r.num - p * r.den : ℤ) : ℝ) = ((q : ℝ) * x - p) * r.den := by
    push_cast
    rw [← hx]
    ring
  have h1 : |(((q : ℤ) * r.num - p * r.den : ℤ) : ℝ)| < 1 := by
    rw [hz, abs_mul, abs_of_pos hb]
    calc |(q : ℝ) * x - p| * r.den < ((r.den : ℝ) + 1)⁻¹ * r.den :=
          mul_lt_mul_of_pos_right hlt hb
      _ < 1 := by
          rw [inv_mul_lt_iff₀ (by positivity)]
          linarith
  have h0 : 0 < |(((q : ℤ) * r.num - p * r.den : ℤ) : ℝ)| := by
    rw [hz, abs_mul, abs_of_pos hb]
    positivity
  have h1' : |(q : ℤ) * r.num - p * r.den| < 1 := by exact_mod_cast h1
  have h0' : 0 < |(q : ℤ) * r.num - p * r.den| := by exact_mod_cast h0
  omega

end EPlusPiCriterion

theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1.H1 :=
  EPlusPiCriterion.irrational_of_approx _
