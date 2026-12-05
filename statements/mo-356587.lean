import Mathlib

namespace OMA.S_mo_356587

/--
https://mathoverflow.net/questions/356587

What is the mean time to the common ancestor of the whole neutral
Wright–Fisher population, through a bounded error as its size grows?
Every individual independently chooses one uniform parent among N.
The occupied function takes the expectation of f of the number of distinct
parents after k such choices. When i labels are occupied the next choice
repeats with probability i/N. The mean number of backward generations from
k lineages obeys the first-step recurrence below, with the self-loop
probability moved to the denominator. A single lineage has already
coalesced. Taking k=N starts with the whole population. The absolute
bound states the asymptotic expansion through its logarithmic term.
There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/
noncomputable def occupied (N : ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | k+1, f => occupied N k (fun i => ((i:ℝ)/N)*f i + (1-(i:ℝ)/N)*f (i+1))

noncomputable def meanTime (N k : ℕ) : ℝ :=
  if k ≤ 1 then 0 else
    (1 + occupied N k (fun i => if h : i < k then meanTime N i else 0)) /
    (1 - occupied N k (fun i => if i = k then 1 else 0))
termination_by k

theorem main : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |meanTime N N - (2*(N:ℝ) - Real.log N / 3)| ≤ C := by
  sorry

end OMA.S_mo_356587
