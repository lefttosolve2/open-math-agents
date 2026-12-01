import OMAReductions.R_LatinSquare_numTransversalsZn_R3
import Mathlib

/-! Bridge: integer bounds `n! ≤ a^n z` and `(b+1)^n z ≤ b^n n!` give `c₁ = 1/a`, `c₂ = b/(b+1)`. -/

namespace OMA.LatinSquareR3H1

theorem bounds_of_int (z : ℕ → ℕ)
    (h : ∃ a b : ℕ, 3 ≤ a ∧ 1 ≤ b ∧ ∀ n ≥ 3, Odd n →
      n.factorial ≤ a ^ n * z n ∧ (b + 1) ^ n * z n ≤ b ^ n * n.factorial) :
    ∃ᵉ (c₁ > (0 : ℝ)) (c₂ < (1 : ℝ)) (_ : c₁ < c₂), ∀ n ≥ 3, Odd n →
      (z n : ℝ) ∈ Set.Icc (c₁ ^ n * n.factorial) (c₂ ^ n * n.factorial) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ha0 : (0 : ℝ) < a := by linarith
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  refine ⟨1 / a, by positivity, b / (b + 1), ?_, ?_, ?_⟩
  · rw [div_lt_one hb1]; linarith
  · rw [div_lt_div_iff₀ ha0 hb1]; nlinarith
  · intro n hn hodd
    obtain ⟨h1, h2⟩ := hab n hn hodd
    have h1R : (n.factorial : ℝ) ≤ (a : ℝ) ^ n * z n := by exact_mod_cast h1
    have h2R : ((b : ℝ) + 1) ^ n * z n ≤ (b : ℝ) ^ n * n.factorial := by exact_mod_cast h2
    have hpa : (0 : ℝ) < (a : ℝ) ^ n := pow_pos ha0 n
    have hpb : (0 : ℝ) < ((b : ℝ) + 1) ^ n := pow_pos hb1 n
    constructor
    · rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_iff₀ hpa]
      linarith
    · rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpb]
      linarith

end OMA.LatinSquareR3H1

theorem OMA.solution : OMA.R_LatinSquare_numTransversalsZn_R3.H1 := by
  intro h
  exact OMA.LatinSquareR3H1.bounds_of_int _ h
