import OMAReductions.R_arxiv_2509_07792_R1_H2_R1
import Mathlib

open Complex LSeries

/-- On the line `re s = 2`, an L-series absolutely convergent at `2` is bounded by the sum of
the absolute values of its terms at `2`. -/
lemma q1 {f : ℕ → ℂ} (hf : LSeriesSummable f 2) (y : ℝ) :
    ‖LSeries f (2 + y * I)‖ ≤ ∑' n, ‖term f 2 n‖ := by
  have hre : (2 + y * I : ℂ).re = (2 : ℂ).re := by simp
  have heq : ∀ n, ‖term f (2 + y * I) n‖ = ‖term f 2 n‖ := by
    intro n; simp only [norm_term_eq, hre]
  have hs : Summable fun n => ‖term f (2 + y * I) n‖ := by
    simp_rw [heq]; exact hf.norm
  calc ‖LSeries f (2 + y * I)‖ = ‖∑' n, term f (2 + y * I) n‖ := rfl
    _ ≤ ∑' n, ‖term f (2 + y * I) n‖ := norm_tsum_le_tsum_norm hs
    _ = ∑' n, ‖term f 2 n‖ := by simp_rw [heq]

lemma q2 (n : ℕ) : LSeriesSummable (logMul^[n] 1) 2 := by
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  rw [absicssaOfAbsConv_logPowMul, abscissaOfAbsConv_one]
  norm_num
  exact_mod_cast (by norm_num : (1:ℝ) < 2)

lemma q3 {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    deriv^[n] riemannZeta =ᶠ[nhds s] deriv^[n] (LSeries 1) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id]
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact (LSeries_one_eq_riemannZeta hz).symm
  | succ n ih =>
    simp only [Function.iterate_succ']
    exact ih.deriv

lemma q4 {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    iteratedDeriv n riemannZeta s = (-1) ^ n * LSeries (logMul^[n] 1) s := by
  rw [iteratedDeriv_eq_iterate, (q3 hs n).eq_of_nhds,
    ← iteratedDeriv_eq_iterate, LSeries_iteratedDeriv]
  rw [abscissaOfAbsConv_one]; exact_mod_cast hs

lemma q5 {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta s = - LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, logDeriv_apply]
  ring

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1.H2 := by
  intro n
  refine ⟨(∑' k, ‖term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) 2 k‖) *
    ∑' k, ‖term (logMul^[n] 1) 2 k‖, fun y => ?_⟩
  have hs : 1 < (2 + y * I : ℂ).re := by simp
  rw [q5 hs, q4 hs, norm_mul, norm_neg, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  exact mul_le_mul
    (q1 (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp)) y)
    (q1 (q2 n) y) (norm_nonneg _)
    (tsum_nonneg fun _ => norm_nonneg _)
