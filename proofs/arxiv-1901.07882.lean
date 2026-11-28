import OMAStatements.S_arxiv_1901_07882
import Mathlib

/-!
The statement fails at `a = 2`. The sum of the first `2n` terms of the progression
`p, q, 2q - p, ...` with `n ≥ 1` contains the first two terms, so it is at least `p + q`, and
`p + q ≥ 2 + 3` for primes `p < q`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_07882.main) := by
  intro h
  obtain ⟨n, p, q, hn, hp, hq, hop, hoq, hlt, hs⟩ := h 2 (by norm_num)
  have hsub : Finset.range 2 ⊆ Finset.range (2 * n) := Finset.range_mono (by omega)
  have hle : ∑ k ∈ Finset.range 2, (k * (q - p) + p) ≤
      ∑ k ∈ Finset.range (2 * n), (k * (q - p) + p) := Finset.sum_le_sum_of_subset hsub
  have h2 : ∑ k ∈ Finset.range 2, (k * (q - p) + p) = p + q := by
    simp [Finset.sum_range_succ]
    omega
  have hp2 : 2 ≤ p := hp.two_le
  omega
