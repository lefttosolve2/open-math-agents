import OMAStatements.S_arxiv_2605_06845
import Mathlib

namespace OMA.S_arxiv_2605_06845

private lemma main_proof :
    ∀ x y M : ℝ, 0 < x → 0 < y → 0 < M → x ≤ M * y * Real.log y →
      Real.exp (1 / M) ≤ x → x / (M * Real.log x) ≤ y := by
  intro x y M hx hy hM hxy hexp
  have hlogx_ge : 1 / M ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos (1 / M)) hexp
    simpa [Real.log_exp] using this
  have hMlogx : 1 ≤ M * Real.log x := by
    have h1 := mul_le_mul_of_nonneg_left hlogx_ge hM.le
    rw [mul_one_div_cancel hM.ne'] at h1
    exact h1
  have hlogx_pos : 0 < Real.log x := by nlinarith
  by_contra hlt
  push Not at hlt
  have hyx : y < x := by
    have hdiv : x / (M * Real.log x) ≤ x := div_le_self hx.le hMlogx
    exact lt_of_lt_of_le hlt hdiv
  have hlogy_lt : Real.log y < Real.log x := Real.log_lt_log hy hyx
  have hlogy_pos : 0 < Real.log y := by
    have hMy : 0 < M * y := mul_pos hM hy
    by_contra hle
    push Not at hle
    have : M * y * Real.log y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMy.le hle
    linarith
  have hprod : M * y * Real.log y < M * (x / (M * Real.log x)) * Real.log x := by
    have h1 : M * y < M * (x / (M * Real.log x)) := mul_lt_mul_of_pos_left hlt hM
    exact mul_lt_mul'' h1 hlogy_lt (mul_pos hM hy).le hlogy_pos.le
  have hrhs : M * (x / (M * Real.log x)) * Real.log x = x := by
    field_simp [hM.ne', hlogx_pos.ne']
  rw [hrhs] at hprod
  linarith

end OMA.S_arxiv_2605_06845

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main := OMA.S_arxiv_2605_06845.main_proof
