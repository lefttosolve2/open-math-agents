import Mathlib

theorem main (k n : ℕ) (hn : 0 < n) (x : Fin n → Fin k) (a : Fin k) :
    (1 / (n : ℝ)) * ∑ i : Fin n, (if x i = a then (1 : ℝ) else 0)
      = ((Finset.univ.filter (fun i => x i = a)).card : ℝ) / n := by
  sorry