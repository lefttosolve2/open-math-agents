import OMAReductions.R_LatinSquare_numTransversalsZn_R3
import Mathlib



theorem OMA.solution : OMA.R_LatinSquare_numTransversalsZn_R3.H1 := by
  rintro ⟨a, b, ha, hb, h⟩
  have ha' : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
  have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by linarith
  refine ⟨1 / (a : ℝ), by positivity, (b : ℝ) / ((b : ℝ) + 1), ?_, ?_, ?_⟩
  · rw [div_lt_one hb1]
    linarith
  · rw [div_lt_div_iff₀ ha0 hb1]
    nlinarith
  · intro n hn hodd
    obtain ⟨h1, h2⟩ := h n hn hodd
    have h1' : (n.factorial : ℝ) ≤ (a : ℝ) ^ n * (LatinSquare.z n : ℝ) := by exact_mod_cast h1
    have h2' : ((b : ℝ) + 1) ^ n * (LatinSquare.z n : ℝ) ≤ (b : ℝ) ^ n * (n.factorial : ℝ) := by
      exact_mod_cast h2
    have hapos : (0 : ℝ) < (a : ℝ) ^ n := by positivity
    have hbpos : (0 : ℝ) < ((b : ℝ) + 1) ^ n := by positivity
    constructor
    · rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_iff₀ hapos]
      linarith [mul_comm ((a : ℝ) ^ n) (LatinSquare.z n : ℝ)]
    · rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hbpos]
      linarith [mul_comm (((b : ℝ) + 1) ^ n) (LatinSquare.z n : ℝ)]
