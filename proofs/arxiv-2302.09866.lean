import OMAStatements.S_arxiv_2302_09866
import Mathlib

/-!
This is Hoeffding's lemma, which Mathlib states with the variance proxy `(‖b - a‖₊ / 2) ^ 2`;
that number equals `(b - a) ^ 2 / 4`.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09866.main := by
  intro Ω _ μ _ X hX a b hb
  have h := hasSubgaussianMGF_of_mem_Icc hX hb
  have e : ((‖b - a‖₊ / 2) ^ 2 : NNReal) = ⟨(b - a) ^ 2 / 4, by positivity⟩ := by
    apply NNReal.eq
    push_cast
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    norm_num
    rfl
  rw [e] at h
  exact h
