import Mathlib

/-!
# Leading asymptotics of an integral with reciprocal Gamma function
Source: https://mathoverflow.net/questions/211156
The asker defines `I_n = -∫_0^1 n^(x-1) / Γ(x-1) dx` and asks for the asymptotic expansion
as `n → ∞`, at least the leading term, noting numerically that `I_n` decays slightly faster
than `1 / log n`. The claim below is that `I_n ~ 1 / (log n)^2`, i.e. `I_n * (log n)^2 → 1`.
-/

namespace OMA.S_mo_211156

/-- The sequence `I_n = -∫_0^1 n^(x-1) / Γ(x-1) dx` from the question. -/
noncomputable def I (n : ℕ) : ℝ := -∫ x in (0:ℝ)..1, (n:ℝ) ^ (x - 1) / Real.Gamma (x - 1)

theorem main : Filter.Tendsto (fun n : ℕ => I n * (Real.log n) ^ 2) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_211156
