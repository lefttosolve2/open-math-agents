import OMAStatements.S_mo_369262
import Mathlib

theorem opus43_nn (n : ℕ) : n * (n + 1) ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; norm_num
    · nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  simp only
  have hd : ∀ z : ℝ, deriv (fun x : ℝ => 2 * x ^ 2) z = 4 * z := by
    intro z
    have h := (hasDerivAt_pow 2 z).const_mul 2
    rw [h.deriv]
    ring
  refine ⟨fun y => by nlinarith [sq_nonneg y], by simp, fun n => ?_, fun C hC => ?_⟩
  · rw [hd]; ring
  · obtain ⟨n, hn⟩ := exists_nat_gt C
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hn; linarith
      · exact h
    refine ⟨n, ?_⟩
    have hs : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hpow : ((n : ℝ) * (n + 1)) ≤ (3 : ℝ) ^ n := by exact_mod_cast opus43_nn n
    rw [abs_pow, abs_neg]
    norm_num
    calc C * Real.sqrt ((n : ℝ) + 1) ≤ C * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hs hC.le
      _ < (n : ℝ) * (n + 1) := by nlinarith
      _ ≤ 3 ^ n := hpow
