import OMAStatements.S_arxiv_2312_15656
import Mathlib

/-!
# arXiv 2312.15656: the stated discrete Grönwall bound is missing a factor `τ` on `β`

The hypothesis `(y (n+1) - y n) / τ ≤ α n * y n + β n` allows `y (n+1) ≤ (1 + τ α n) y n + τ β n`,
so the correct bound carries `τ ∑ β`. With `τ = 10`, `α = 0`, `β = 1`, `y 0 = 0` and `y n = 10` for
`n ≥ 1`, every hypothesis holds, but at `m = 1` the claim reads `10 ≤ exp 0 * (0 + 1) = 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_15656.main) := by
  intro h
  have key := h 10 (fun n => if n = 0 then 0 else 10) (fun _ => 0) (fun _ => 1) (by norm_num)
    (fun n hn => by
      have : n ≠ 0 := by omega
      simp [this])
    (fun n => by
      by_cases hn : n = 0
      · subst hn; norm_num
      · simp [hn])
    1 le_rfl
  norm_num at key
