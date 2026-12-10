import OMAStatements.S_arxiv_2005_11661
import Mathlib.Tactic

open OMA.S_arxiv_2005_11661

private theorem root_bound (a b : ℝ) (ha : 0 < a) (z : ℂ)
    (hz : z ^ 2 + (a : ℂ) * z + (b : ℂ) = 0) :
    (3 / 16 * a ^ 2 ≤ b → z.re ≤ -a / 4) ∧
    (b < 3 / 16 * a ^ 2 → z.im = 0 ∧
      (z.re ≤ -(3 / 4) * a ∨ (-a / 2 ≤ z.re ∧ z.re ≤ -b / a))) := by
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero] at hr
  simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero] at hi
  have him : z.im * (2 * z.re + a) = 0 := by linear_combination hi
  rcases mul_eq_zero.mp him with hzero | hhalf
  · rw [hzero] at hr
    simp only [mul_zero, sub_zero] at hr
    constructor
    · intro hb
      by_contra! h
      have hp : 0 < (z.re + a / 4) * (z.re + 3 * a / 4) :=
        mul_pos (by linarith) (by linarith)
      nlinarith only [hr, hb, hp]
    · intro hb
      refine ⟨hzero, ?_⟩
      by_cases hl : z.re ≤ -(3 / 4) * a
      · exact Or.inl hl
      · right
        constructor
        · by_contra! hh
          have hp : (z.re + a / 4) * (z.re + 3 * a / 4) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          nlinarith only [hr, hb, hp]
        · apply (le_div_iff₀ ha).2
          nlinarith only [hr, sq_nonneg z.re]
  · have he : z.re = -a / 2 := by linarith
    constructor
    · intro _
      linarith
    · intro hb
      exfalso
      rw [he] at hr
      nlinarith only [hr, hb, sq_nonneg z.im, sq_nonneg a]

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_11661.main := by
  intro ν η ξ₁ ξ₂ hν hη hξ lam hlam
  have ha : 0 < η * ξ₁ ^ 2 + ν * ξ₂ ^ 2 := by
    by_cases hx : ξ₁ = 0
    · have hy : ξ₂ ≠ 0 := by
        intro h
        apply hξ
        simp [hx, h]
      have hp := mul_pos hν (sq_pos_of_ne_zero hy)
      have hn := mul_nonneg hη.le (sq_nonneg ξ₁)
      linarith
    · have hp := mul_pos hη (sq_pos_of_ne_zero hx)
      have hn := mul_nonneg hν.le (sq_nonneg ξ₂)
      linarith
  exact root_bound _ _ ha lam hlam
