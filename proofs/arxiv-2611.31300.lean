import OMAStatements.S_arxiv_2611_31300
import Mathlib

/-!
arXiv 2611.31300: even-parity probability of a binomial variable.
Induct on n: the recurrence is E(n+1) = (1-2p) E(n) + p, which preserves the
closed form (1 + (1-2p)^n)/2. The lower bound follows from (1-2p)^n ≥ 0.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31300.main := by
  intro n p _ hp
  have h : OMA.S_arxiv_2611_31300.evenProbability p n = (1 + (1-2*p)^n)/2 := by
    induction n with
    | zero => norm_num [OMA.S_arxiv_2611_31300.evenProbability]
    | succ k ih =>
      rw [OMA.S_arxiv_2611_31300.evenProbability, ih]
      ring
  refine ⟨h, ?_⟩
  rw [h]
  have h0 : 0 ≤ (1-2*p)^n := pow_nonneg (by linarith) n
  linarith
