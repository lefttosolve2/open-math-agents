import OMAStatements.S_mo_252352
open OMA.S_mo_252352
open Polynomial
namespace OMAAux_S_mo_252352
open Polynomial
theorem main_aux : ¬ (∀ (n : ℕ) (p : ℝ[X]), 0 < n → p.natDegree = 2 * n → p.comp (-X) = p →
      p.roots.card = p.natDegree →
        ∃ q : ℝ[X], q.natDegree = n ∧ (∀ x ∈ q.roots, 0 ≤ x) ∧ p = q * q.comp (-X)) := by
  intro h
  have hn : (X ^ 2 - 1 : ℝ[X]) = (X - C 1) * (X - C (-1)) := by
    rw [map_neg, map_one]
    ring
  have ne : ((X - C 1) * (X - C (-1)) : ℝ[X]) ≠ 0 := mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))
  have deg : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 * 1 := by
    rw [← C_1, natDegree_X_pow_sub_C]
  have ev : (X ^ 2 - 1 : ℝ[X]).comp (-X) = X ^ 2 - 1 := by
    rw [sub_comp, pow_comp, X_comp, one_comp, neg_sq]
  have rt : (X ^ 2 - 1 : ℝ[X]).roots.card = (X ^ 2 - 1 : ℝ[X]).natDegree := by
    rw [deg, hn, roots_mul ne, roots_X_sub_C, roots_X_sub_C]
    rfl
  obtain ⟨q, _, _, e⟩ := h 1 (X ^ 2 - 1) one_pos deg ev rt
  have := congrArg (fun r : ℝ[X] => r.eval 0) e
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul, eval_comp, eval_neg, neg_zero] at this
  norm_num at this
  nlinarith [mul_self_nonneg (q.eval 0)]
end OMAAux_S_mo_252352

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by exact @OMAAux_S_mo_252352.main_aux
