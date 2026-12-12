import OMAStatements.S_mse_209888
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_209888.main := by
  intro n hn
  have hnat : n ^ n ≤ n.factorial ^ 2 := by
    have h1 : ∏ j ∈ Finset.range n, (j + 1) = n.factorial := Finset.prod_range_add_one_eq_factorial n
    have h2 : ∏ j ∈ Finset.range n, (n - 1 - j + 1) = n.factorial := by
      rw [← h1]
      exact Finset.prod_range_reflect (fun j => j + 1) n
    calc n ^ n = ∏ j ∈ Finset.range n, n := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range n, ((j + 1) * (n - 1 - j + 1)) := by
        apply Finset.prod_le_prod'
        intro j hj
        rw [Finset.mem_range] at hj
        obtain ⟨m, hm⟩ : ∃ m, n = j + m + 1 := ⟨n - 1 - j, by omega⟩
        have e : n - 1 - j + 1 = m + 1 := by omega
        rw [e, hm]
        nlinarith
      _ = n.factorial ^ 2 := by rw [Finset.prod_mul_distrib, h1, h2, sq]
  have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs : (Real.sqrt (n : ℝ)) ^ n ≤ n.factorial := by
    rw [← pow_le_pow_iff_left₀ (pow_nonneg hpos.le n) (by positivity : (0:ℝ) ≤ (n.factorial : ℝ)) two_ne_zero]
    rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact_mod_cast hnat
  rw [le_div_iff₀ (pow_pos hpos n)]
  linarith
