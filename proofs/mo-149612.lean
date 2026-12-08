import OMAStatements.S_mo_149612

open OMA.S_mo_149612

theorem OMA.solution : type_of% @OMA.S_mo_149612.main := by
  refine ⟨by norm_num [disc], by norm_num [disc], by norm_num [hessian], ?_⟩
  intro p q r s hdet ε hε h
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have h1m := h 1 (-1)
  simp only [cubic] at h10 h01 h11 h1m
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hd2 : (p * s - q * r) ^ 2 = 1 := by rcases hdet with h | h <;> rw [h] <;> norm_num
  -- coefficients of the substituted form
  have hA : p ^ 3 + 3 * p ^ 2 * r - 33 * p * r ^ 2 - 113 * r ^ 3 = 2 * ε := by
    linear_combination h10
  have hB : 3 * p ^ 2 * q + 3 * (p ^ 2 * s + 2 * p * q * r) - 33 * (2 * p * r * s + q * r ^ 2)
      - 113 * (3 * r ^ 2 * s) = 18 * ε := by
    have : 2 * (3 * p ^ 2 * q + 3 * (p ^ 2 * s + 2 * p * q * r) - 33 * (2 * p * r * s + q * r ^ 2)
      - 113 * (3 * r ^ 2 * s)) = 36 * ε := by
      linear_combination h11 - h1m - 2 * h01
    linarith
  have hC : 3 * p * q ^ 2 + 3 * (2 * p * q * s + q ^ 2 * r) - 33 * (p * s ^ 2 + 2 * q * r * s)
      - 113 * (3 * r * s ^ 2) = 36 * ε := by
    have : 2 * (3 * p * q ^ 2 + 3 * (2 * p * q * s + q ^ 2 * r) - 33 * (p * s ^ 2 + 2 * q * r * s)
      - 113 * (3 * r * s ^ 2)) = 72 * ε := by
      linear_combination h11 + h1m - 2 * h10
    linarith
  have hcov : (3 * p ^ 2 * q + 3 * (p ^ 2 * s + 2 * p * q * r) - 33 * (2 * p * r * s + q * r ^ 2)
      - 113 * (3 * r ^ 2 * s)) ^ 2 - 3 * (p ^ 3 + 3 * p ^ 2 * r - 33 * p * r ^ 2 - 113 * r ^ 3)
      * (3 * p * q ^ 2 + 3 * (2 * p * q * s + q ^ 2 * r) - 33 * (p * s ^ 2 + 2 * q * r * s)
      - 113 * (3 * r * s ^ 2)) = (p * s - q * r) ^ 2 * (108 * p ^ 2 + 918 * p * r + 2106 * r ^ 2) := by
    ring
  rw [hA, hB, hC, hd2] at hcov
  have hq : 2 * p ^ 2 + 17 * p * r + 39 * r ^ 2 = 2 := by
    have : (18 * ε) ^ 2 - 3 * (2 * ε) * (36 * ε) = 108 := by
      have : (18 * ε) ^ 2 - 3 * (2 * ε) * (36 * ε) = (324 - 216) * ε ^ 2 := by ring
      rw [this, hε2]; norm_num
    linarith
  have hr : r = 0 := by
    have : (4 * p + 17 * r) ^ 2 + 23 * r ^ 2 = 16 := by nlinarith
    have : r ^ 2 < 1 := by nlinarith [sq_nonneg (4 * p + 17 * r)]
    nlinarith [sq_nonneg r]
  subst hr
  have hp : p ^ 2 = 1 := by nlinarith
  have hp1 : p = 1 ∨ p = -1 := by
    have : (p - 1) * (p + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hp1 with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num at hA
