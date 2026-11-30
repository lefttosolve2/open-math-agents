import OMAStatements.S_arxiv_2611_22692
import Mathlib

/-!
arxiv-2611.22692: the even part of a binomial expansion,
`∑_j (1 + (−1)^j) p^j q^(n−j) C(n,j) = (p+q)^n + (q−p)^n`
(arXiv 2611.22692, equation (8)).

Expand `(p+q)^n` and `(q−p)^n = ((−p)+q)^n` by the binomial theorem and add the two sums term by
term, using `(−p)^j = (−1)^j p^j`.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_22692.main := by
  intro n p q
  have h2 : q - p = -p + q := by ring
  rw [h2, add_pow, add_pow, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow]
  ring
