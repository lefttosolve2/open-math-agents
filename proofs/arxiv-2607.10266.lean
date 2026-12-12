import OMAStatements.S_arxiv_2607_10266

-- Problem: arxiv-2607.10266
-- Each identity is the second hypothesis at (x, x^-1, y), (x, 1, y), (x^-1, 1, y); the last uses associativity and op a (op 1 b) = op a b (hypothesis at x = 1).

open OMA.S_arxiv_2607_10266

theorem mainProof : ∀ (S : Type) [Group S] (op : S → S → S),
    (∀ x y z, op (op x y) z = op x (op y z)) →
    (∀ x y z, x * op y z = op (x*y) (x * op x⁻¹ z)) →
    ∀ x y, (x * op x⁻¹ y = op 1 (x * op x⁻¹ y)) ∧
      (op x (x * op x⁻¹ y) = x * op 1 y) ∧
      (op x⁻¹ (x⁻¹ * op x y) = x⁻¹ * op 1 y) ∧
      (op (op x 1) y = op x y) := by
  intro S _ op hassoc h x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h x x⁻¹ y
    rwa [mul_inv_cancel] at this
  · have := h x 1 y
    rw [mul_one] at this
    exact this.symm
  · have := h x⁻¹ 1 y
    rw [mul_one, inv_inv] at this
    exact this.symm
  · have h1 : ∀ a b, op a (op 1 b) = op a b := by
      intro a b
      have := h 1 a b
      simp only [one_mul, inv_one] at this
      exact this.symm
    rw [hassoc, h1]

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_10266.main := mainProof
