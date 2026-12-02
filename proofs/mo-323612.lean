import OMAStatements.S_mo_323612

-- Problem: eigenvalues of two 6 x 6 block matrices (MathOverflow 323612)
-- Credit: @yhay81
-- Proof: for an eigenvector (x, y) one gets y = (D - mu) x and l + c|x|^2 = mu d - mu^2 |x|^2 with
-- l = 2|x0-x1|^2 + 2|x1-x2|^2, d = |x0|^2 + |x2|^2; real and imaginary parts give the sign of re mu.

namespace OMA.P323612

open OMA.S_mo_323612 Complex ComplexConjugate

theorem nsq (z : ℂ) : ((normSq z : ℝ) : ℂ) = conj z * z := by
  rw [Complex.normSq_eq_conj_mul_self]

/-- The quadratic identity behind both parts; `c = 0` for `A₁` and `c = 1` for `A₂`. -/
theorem key (c μ x0 x1 x2 : ℂ)
    (h4 : (2 + c) * x0 - 2 * x1 = μ * ((1 - μ) * x0))
    (h5 : -2 * x0 + (4 + c) * x1 - 2 * x2 = μ * (-(μ * x1)))
    (h6 : -2 * x1 + (2 + c) * x2 = μ * ((1 - μ) * x2)) :
    (((2 * normSq (x0 - x1) + 2 * normSq (x1 - x2) : ℝ)) : ℂ) +
      c * ((normSq x0 + normSq x1 + normSq x2 : ℝ) : ℂ) =
      μ * ((normSq x0 + normSq x2 : ℝ) : ℂ) - μ ^ 2 * ((normSq x0 + normSq x1 + normSq x2 : ℝ) : ℂ) := by
  push_cast
  rw [nsq, nsq, nsq, nsq, nsq, map_sub, map_sub]
  linear_combination (conj x0) * h4 + (conj x1) * h5 + (conj x2) * h6

/-- Real form: `l + c a = μ d - μ² a` with `a > 0`, `d, l ≥ 0` gives `re μ ≥ 0`, and `re μ > 0`
when `c = 1` and `d > 0`. -/
theorem re_nonneg (μ : ℂ) (l a d c : ℝ) (hl : 0 ≤ l) (ha : 0 < a) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (h : ((l : ℂ) + (c : ℂ) * (a : ℂ)) = μ * (d : ℂ) - μ ^ 2 * (a : ℂ)) :
    0 ≤ μ.re ∧ (0 < c → (μ.im ≠ 0 → 0 < d) → 0 < μ.re) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  constructor
  · by_cases ht : μ.im = 0
    · rw [ht] at hre
      by_contra hs
      push Not at hs
      nlinarith [mul_pos (mul_pos (neg_pos.2 hs) (neg_pos.2 hs)) ha, mul_nonneg hc ha.le]
    · have : d = 2 * μ.re * a := by
        have h2 : μ.im * (d - 2 * μ.re * a) = 0 := by linarith
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 ht
        · linarith
      nlinarith
  · intro hc0 hdpos
    by_cases ht : μ.im = 0
    · rw [ht] at hre
      by_contra hs
      push Not at hs
      nlinarith [mul_pos hc0 ha, mul_nonneg (mul_nonneg (neg_nonneg.2 hs) (neg_nonneg.2 hs)) ha.le]
    · have hd' := hdpos ht
      have : d = 2 * μ.re * a := by
        have h2 : μ.im * (d - 2 * μ.re * a) = 0 := by linarith
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 ht
        · linarith
      nlinarith

end OMA.P323612

open OMA.S_mo_323612 OMA.P323612 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_323612.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ v hv h
    have e : ∀ i, (A₁.mulVec v) i = (μ • v) i := fun i => congrFun h i
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
    have e5 := e 5
    simp [A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e0 e1 e2 e3 e4 e5
    have h4 : (2 + 0) * v 0 - 2 * v 1 = μ * ((1 - μ) * v 0) := by
      linear_combination e3 - μ * e0
    have h5 : -2 * v 0 + (4 + 0) * v 1 - 2 * v 2 = μ * (-(μ * v 1)) := by
      linear_combination e4 - μ * e1
    have h6 : -2 * v 1 + (2 + 0) * v 2 = μ * ((1 - μ) * v 2) := by
      linear_combination e5 - μ * e2
    have K := key 0 μ (v 0) (v 1) (v 2) h4 h5 h6
    have ha : 0 < normSq (v 0) + normSq (v 1) + normSq (v 2) := by
      by_contra hn
      push Not at hn
      have z0 : v 0 = 0 := by
        have := normSq_nonneg (v 0); have := normSq_nonneg (v 1); have := normSq_nonneg (v 2)
        exact normSq_eq_zero.1 (by linarith)
      have z1 : v 1 = 0 := by
        have := normSq_nonneg (v 0); have := normSq_nonneg (v 1); have := normSq_nonneg (v 2)
        exact normSq_eq_zero.1 (by linarith)
      have z2 : v 2 = 0 := by
        have := normSq_nonneg (v 0); have := normSq_nonneg (v 1); have := normSq_nonneg (v 2)
        exact normSq_eq_zero.1 (by linarith)
      apply hv
      ext i; fin_cases i
      · exact z0
      · exact z1
      · exact z2
      · show v 3 = 0; linear_combination -e0 + (1 - μ) * z0
      · show v 4 = 0; linear_combination -e1 - μ * z1
      · show v 5 = 0; linear_combination -e2 + (1 - μ) * z2
    have := re_nonneg μ (2 * normSq (v 0 - v 1) + 2 * normSq (v 1 - v 2))
      (normSq (v 0) + normSq (v 1) + normSq (v 2)) (normSq (v 0) + normSq (v 2)) 0
      (by have := normSq_nonneg (v 0 - v 1); have := normSq_nonneg (v 1 - v 2); linarith) ha
      (by have := normSq_nonneg (v 0); have := normSq_nonneg (v 2); linarith) le_rfl (by push_cast at K ⊢; linear_combination K)
    exact this.1
  · refine ⟨![1, 1, 1, 1, 0, 1], ?_, ?_⟩
    · intro h; have := congrFun h 0; simp at this
    · ext i; fin_cases i <;> simp [A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num
  · intro μ v hv h
    have e : ∀ i, (A₂.mulVec v) i = (μ • v) i := fun i => congrFun h i
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
    have e5 := e 5
    simp [A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e0 e1 e2 e3 e4 e5
    have h4 : (2 + 1) * v 0 - 2 * v 1 = μ * ((1 - μ) * v 0) := by
      linear_combination e3 - μ * e0
    have h5 : -2 * v 0 + (4 + 1) * v 1 - 2 * v 2 = μ * (-(μ * v 1)) := by
      linear_combination e4 - μ * e1
    have h6 : -2 * v 1 + (2 + 1) * v 2 = μ * ((1 - μ) * v 2) := by
      linear_combination e5 - μ * e2
    have K := key 1 μ (v 0) (v 1) (v 2) h4 h5 h6
    have hzero : v 0 = 0 → v 1 = 0 → v 2 = 0 → False := by
      intro z0 z1 z2
      apply hv
      ext i; fin_cases i
      · exact z0
      · exact z1
      · exact z2
      · show v 3 = 0; linear_combination -e0 + (1 - μ) * z0
      · show v 4 = 0; linear_combination -e1 - μ * z1
      · show v 5 = 0; linear_combination -e2 + (1 - μ) * z2
    have ha : 0 < normSq (v 0) + normSq (v 1) + normSq (v 2) := by
      by_contra hn
      push Not at hn
      have := normSq_nonneg (v 0); have := normSq_nonneg (v 1); have := normSq_nonneg (v 2)
      exact hzero (normSq_eq_zero.1 (by linarith)) (normSq_eq_zero.1 (by linarith))
        (normSq_eq_zero.1 (by linarith))
    have hd : μ.im ≠ 0 → 0 < normSq (v 0) + normSq (v 2) := by
      intro _
      by_contra hn
      push Not at hn
      have := normSq_nonneg (v 0); have := normSq_nonneg (v 2)
      have z0 : v 0 = 0 := normSq_eq_zero.1 (by linarith)
      have z2 : v 2 = 0 := normSq_eq_zero.1 (by linarith)
      have z1 : v 1 = 0 := by
        rw [z0] at h4; linear_combination -h4 / 2
      exact hzero z0 z1 z2
    have := re_nonneg μ (2 * normSq (v 0 - v 1) + 2 * normSq (v 1 - v 2))
      (normSq (v 0) + normSq (v 1) + normSq (v 2)) (normSq (v 0) + normSq (v 2)) 1
      (by have := normSq_nonneg (v 0 - v 1); have := normSq_nonneg (v 1 - v 2); linarith) ha
      (by have := normSq_nonneg (v 0); have := normSq_nonneg (v 2); linarith) zero_le_one (by push_cast at K ⊢; linear_combination K)
    exact this.2 one_pos hd
