import OMAStatements.S_arxiv_2312_15845
import Mathlib

namespace OMA.P2312

/-- Telescoping form: the finite sum equals `260/27 - P(n+1) * (1/4)^(n+1)` with
`P(m) = (4/3) m^2 + (104/9) m + 692/27`; only the upper bound is needed. -/
lemma claim (n : ℕ) :
    (∑ t ∈ Finset.Ico 1 (n + 1), ((t : ℝ) + 4) ^ 2 * (1 / 4 : ℝ) ^ t)
      ≤ 260 / 27 - ((4 / 3 : ℝ) * ((n : ℝ) + 1) ^ 2 + (104 / 9) * ((n : ℝ) + 1) + 692 / 27)
          * (1 / 4 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
    have hpow : (1 / 4 : ℝ) ^ (k + 1 + 1) = (1 / 4 : ℝ) ^ (k + 1) / 4 := by
      rw [pow_succ]; ring
    rw [hpow]
    push_cast
    nlinarith [ih]

lemma main_bound (T : ℕ) :
    (∑ t ∈ Finset.Ico 1 T, ((t : ℝ) + 4) ^ 2 * (1 / 4 : ℝ) ^ t) ≤ 14 := by
  cases T with
  | zero => simp
  | succ n =>
    have h := claim n
    have hP : (0 : ℝ) ≤ ((4 / 3 : ℝ) * ((n : ℝ) + 1) ^ 2 + (104 / 9) * ((n : ℝ) + 1) + 692 / 27)
          * (1 / 4 : ℝ) ^ (n + 1) := by positivity
    linarith

end OMA.P2312

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15845.main := by
  intro T
  exact OMA.P2312.main_bound T
