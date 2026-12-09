import OMAStatements.S_mse_2291895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2291895.main := by
  intro f K _ h x y
  have h' : ∀ a b : ℝ, |f a - f b| ≤ K * (a - b) ^ 2 := by
    intro a b
    rw [← sq_abs (a - b)]
    exact h a b
  have key : ∀ n : ℕ, ∀ a b : ℝ, |f a - f b| ≤ K * (a - b) ^ 2 / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro a b
      simpa using h' a b
    | succ n ih =>
      intro a b
      have h1 := ih a ((a + b) / 2)
      have h2 := ih ((a + b) / 2) b
      have h3 := abs_sub_le (f a) (f ((a + b) / 2)) (f b)
      have e : K * (a - (a + b) / 2) ^ 2 / 2 ^ n + K * ((a + b) / 2 - b) ^ 2 / 2 ^ n
          = K * (a - b) ^ 2 / 2 ^ (n + 1) := by
        rw [pow_succ]
        field_simp
        ring
      linarith
  have hlim : Filter.Tendsto (fun n : ℕ => K * (x - y) ^ 2 / 2 ^ n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h0 : |f x - f y| ≤ 0 := ge_of_tendsto' hlim (fun n => key n x y)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
