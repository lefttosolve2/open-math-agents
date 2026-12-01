import OMAStatements.S_arxiv_2308_11832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11832.main := by
  intro V _ _ Q hQ hQ2 Φ₂ Ψ a b Φ Φdual
  have hb : b * b = (4 - Q ^ 2) / 4 := by
    have h4 : 0 ≤ 4 - Q ^ 2 := by nlinarith
    simp only [b]
    rw [div_mul_div_comm, Real.mul_self_sqrt h4]
    norm_num
  have hab : a * a + b * b = 1 := by
    rw [hb]
    simp only [a]
    ring
  constructor
  · simp only [Φ, Φdual, smul_add, smul_sub, smul_smul]
    rw [show (a * a) • Φ₂ + (a * b) • Ψ + ((b * b) • Φ₂ - (b * a) • Ψ)
        = (a * a + b * b) • Φ₂ + (a * b - b * a) • Ψ by
      rw [add_smul, sub_smul]; abel]
    rw [hab, mul_comm a b, sub_self, zero_smul, add_zero, one_smul]
  · simp only [Φ, Φdual, smul_add, smul_sub, smul_smul]
    rw [show (b * a) • Φ₂ + (b * b) • Ψ - ((a * b) • Φ₂ - (a * a) • Ψ)
        = (b * a - a * b) • Φ₂ + (a * a + b * b) • Ψ by
      rw [add_smul, sub_smul]; abel]
    rw [hab, mul_comm b a, sub_self, zero_smul, zero_add, one_smul]
