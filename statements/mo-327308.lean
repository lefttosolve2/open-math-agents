import Mathlib

/-!
# Real analytic function of one variable with given set of values

Source: https://mathoverflow.net/questions/327308
Credit: @marcusbuffett

Question (MathOverflow 327308, 2019). Given two strictly increasing bounded sequences of reals
`x_n` and `y_n`, is there a real analytic function `f`, defined on an open neighbourhood of
`x = sup x_n`, with `f (x_{n_k}) = y_{n_k}` along some subsequence? In an edit the asker adds
the extra assumption (in its strongest form) that `|x_n - x| / |y_n - y|` tends to a limit in
`(0, ∞)`, where `y = sup y_n`.

`main` states the negative answer, even under that extra assumption: it is not the case that
for all such sequences there are an open set `U ∋ sup x_n`, a function `f` analytic at every
point of `U`, and a strictly increasing `φ : ℕ → ℕ` with `f (x (φ k)) = y (φ k)` for all `k`.
-/

namespace OMA.S_mo_327308

/-- Not every pair of strictly increasing bounded real sequences with
`|x_n - sup x| / |y_n - sup y|` tending to a positive limit is interpolated, along a
subsequence, by a function analytic on an open neighbourhood of `sup x`. -/
theorem main :
    ¬ ∀ (x y : ℕ → ℝ), StrictMono x → StrictMono y → BddAbove (Set.range x) →
      BddAbove (Set.range y) →
      (∃ L : ℝ, 0 < L ∧ Filter.Tendsto (fun n => |x n - ⨆ i, x i| / |y n - ⨆ i, y i|)
        Filter.atTop (nhds L)) →
      ∃ (f : ℝ → ℝ) (U : Set ℝ), IsOpen U ∧ (⨆ i, x i) ∈ U ∧ AnalyticOnNhd ℝ f U ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, f (x (φ k)) = y (φ k) := by
  sorry

end OMA.S_mo_327308
