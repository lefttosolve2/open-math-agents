import OMAStatements.S_arxiv_2606_15086
import Mathlib

/-!
Proof idea: rewrite the ledger inequality as
`B (k+1) - B k + l * B k <= max (Sup k - Tax k) 0 + Leak k` and sum it over `k < n`
(induction on `n`). The left side telescopes to `B n - B 0 + l * sum B k`. Then use
`B N >= 0` and `sum_{k<N} B k >= N * eps`.
-/

namespace OMA.Helpers

theorem ledger_telescope_bound (l : ℝ) (N : ℕ) (B Sup Tax Leak : ℕ → ℝ)
    (hled : ∀ k < N, B (k + 1) - (1 - l) * B k ≤ Sup k - Tax k + Leak k) :
    ∀ n, n ≤ N → B n - B 0 + l * ∑ k ∈ Finset.range n, B k ≤
      ∑ k ∈ Finset.range n, (max (Sup k - Tax k) 0 + Leak k) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := hled n (by omega)
    have h3 : Sup n - Tax n ≤ max (Sup n - Tax n) 0 := le_max_left _ _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    nlinarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_15086.main := by
  intro l ε N B Sup Tax Leak hl0 _ hB hled hε
  have hk := OMA.Helpers.ledger_telescope_bound l N B Sup Tax Leak hled N le_rfl
  rw [Finset.sum_add_distrib] at hk
  have hS : (N : ℝ) * ε ≤ ∑ k ∈ Finset.range N, B k := by
    have h := Finset.card_nsmul_le_sum (Finset.range N) B ε
      (fun k hk => hε k (Finset.mem_range.mp hk))
    simpa [nsmul_eq_mul] using h
  have hS' : l * ((N : ℝ) * ε) ≤ l * ∑ k ∈ Finset.range N, B k :=
    mul_le_mul_of_nonneg_left hS hl0.le
  have hBN := hB N
  have : l * ε * (N : ℝ) = l * ((N : ℝ) * ε) := by ring
  linarith
