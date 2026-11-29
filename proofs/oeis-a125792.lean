import OMAStatements.S_oeis_a125792

open OMA.S_oeis_a125792 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a125792.main := fun n _ => by
  have S n k : T (n + 1) k = ∑ j ∈ range (k + 1), T n (2 * j) := by
    induction k with
    | zero => cases n <;> simp [T]
    | succ k ih => rw [sum_range_succ, T, ih]
  have H n k : T (n + 1) (2 * k) = N n (2 * k + 1) := by
    induction n generalizing k with
    | zero => simp [S, T, N]
    | succ n ih =>
      rw [S, N, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
      exact sum_congr (by simp) fun j _ => by rw [ih]; congr 1; omega
  exact H n 1
