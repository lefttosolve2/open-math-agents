import OMAStatements.S_arxiv_2611_24180
import Mathlib

/-!
arxiv-2611.24180: maximum minus average bound,
`f 0 − (∑ f)/(n+1) ≤ n/(n+1) · (f 0 − m)` whenever `m ≤ f i` for all `i`
(arXiv 2611.24180, proof of Lemma 3.1).

Split off the `i = 0` term of the sum. The remaining `n` terms are each at least `m`, so their
sum is at least `n m`; after clearing the denominator `n + 1` the claim is
`n f 0 − ∑_{i ≥ 1} f i ≤ n (f 0 − m)`.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_24180.main := by
  intro n f m hm
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Fin.sum_univ_succ]
  have h1 : (n : ℝ) * m ≤ ∑ i : Fin n, f i.succ := by
    calc (n : ℝ) * m = ∑ _i : Fin n, m := by simp
      _ ≤ ∑ i : Fin n, f i.succ := Finset.sum_le_sum fun i _ => hm i.succ
  have e1 : f 0 - (f 0 + ∑ i : Fin n, f i.succ) / ((n : ℝ) + 1) =
      ((n : ℝ) * f 0 - ∑ i : Fin n, f i.succ) / ((n : ℝ) + 1) := by
    rw [eq_div_iff hn.ne', sub_mul, div_mul_cancel₀ _ hn.ne']
    ring
  rw [e1, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hn.le
  linarith
