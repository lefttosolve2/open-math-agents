import OMAStatements.S_mse_127791
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_127791.main := by
  intro u hu h
  have H : ∀ n : ℕ, 2 ≤ n → ∑ i ∈ Finset.Ico 1 n, 1 / (u i * u (i + 1)) = ((n : ℝ) - 1) / (u 1 * u n) := by
    intro n hn
    rcases (show n = 2 ∨ 3 ≤ n by omega) with h2 | h3
    · subst h2
      rw [show Finset.Ico 1 2 = {1} by first | rfl | decide, Finset.sum_singleton]
      norm_num
    · exact h n h3
  have key : ∀ n : ℕ, 2 ≤ n → (n : ℝ) * u n = ((n : ℝ) - 1) * u (n + 1) + u 1 := by
    intro n hn
    have h1 := H (n + 1) (by omega)
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n), H n hn] at h1
    push_cast at h1
    have a := hu 1
    have b := hu n
    have c := hu (n + 1)
    have hA : ((n : ℝ) - 1) / (u 1 * u n) * (u 1 * u n) = (n : ℝ) - 1 := by field_simp
    have hB : 1 / (u n * u (n + 1)) * (u n * u (n + 1)) = 1 := by field_simp
    have hC : ((n : ℝ) + 1 - 1) / (u 1 * u (n + 1)) * (u 1 * u (n + 1)) = (n : ℝ) + 1 - 1 := by field_simp
    linear_combination -(u 1 * u n * u (n + 1)) * h1 + u (n + 1) * hA + u 1 * hB - u n * hC
  have main : ∀ n : ℕ, 1 ≤ n → u n = u 1 + ((n : ℝ) - 1) * (u 2 - u 1) ∧ u (n + 1) = u 1 + (n : ℝ) * (u 2 - u 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      constructor <;> norm_num
      all_goals ring
    | succ m hm ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      have k := key (m + 1) (by omega)
      push_cast at k
      rw [ih.2] at k
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have e : (m : ℝ) * (u (m + 1 + 1) - (u 1 + ((m : ℝ) + 1) * (u 2 - u 1))) = 0 := by linear_combination -k
      rcases mul_eq_zero.mp e with h0 | h0
      · linarith
      · push_cast
        linarith
  refine ⟨u 2 - u 1, fun n hn => ?_⟩
  have hm := main n hn
  linear_combination hm.2 - hm.1
