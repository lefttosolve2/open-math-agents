import OMAStatements.S_arxiv_1902_01819
import Mathlib

open Polynomial OMA.S_arxiv_1902_01819 in
lemma OMA.coef_aux (q : ℚ) (hq : q ≠ 0) : ∀ n : ℕ,
    aeval q⁻¹ (Coef n 0) = aeval q (Coef n 0) / q ^ (2 * n) ∧
    aeval q⁻¹ (Coef n 1) = -q * aeval q (Coef n 1) / q ^ (2 * n) ∧
    aeval q⁻¹ (Coef n 2) = -q * aeval q (Coef n 2) / q ^ (2 * n) ∧
    aeval q⁻¹ (Coef n 3) = q ^ 2 * aeval q (Coef n 3) / q ^ (2 * n) ∧
    aeval q⁻¹ (Coef n 4) = q ^ 2 * aeval q (Coef n 4) / q ^ (2 * n) ∧
    aeval q⁻¹ (Coef n 5) = -q ^ 3 * aeval q (Coef n 5) / q ^ (2 * n) := by
  intro n
  induction n with
  | zero => simp [Coef]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    have hE : q ^ (2 * n) ≠ 0 := pow_ne_zero _ hq
    have hE' : q ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ hq
    simp only [Coef, Matrix.cons_val, map_sub, map_add, map_mul, map_neg, map_pow, map_one,
      aeval_X, h0, h1, h2, h3, h4, h5]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

open Polynomial OMA.S_arxiv_1902_01819 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01819.main := by
  intro n hn q hq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := OMA.coef_aux q hq (m + 1)
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have e2 : 2 * (m + 1) - 2 = 2 * m := by omega
  have hE : q ^ (2 * m) ≠ 0 := pow_ne_zero _ hq
  have hE' : q ^ (2 * (m + 1)) ≠ 0 := pow_ne_zero _ hq
  rw [e1, e2, h0, h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
