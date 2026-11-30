import OMAReductions.R_Erdos693_erdos_693_R2

namespace A7Erdos693

lemma natLog_le_sq (n : ℕ) (hn : 8 ≤ n) : ((Nat.log 2 n : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  have hpow : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 hn0
  have hpowR : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at this
  have h8 : Real.log (8 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h8' : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hL : 1 ≤ Real.log 2 * Real.log (n : ℝ) := by nlinarith
  have hk0 : (0 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by positivity
  nlinarith

end A7Erdos693

theorem OMA.solution : OMA.R_Erdos693_erdos_693_R2.H1 := by
  intro h
  obtain ⟨C, hC⟩ := h
  refine ⟨2 * C, fun k hk => ?_⟩
  obtain ⟨N, hN⟩ := hC k hk
  rw [Filter.eventually_atTop]
  refine ⟨max N 8, fun n hn x y hxy => ?_⟩
  have h1 := hN n (le_of_max_le_left hn) x y hxy
  have hxy' : x < y := hxy.2.2.1
  have hcast : ((y : ℝ) - (x : ℝ)) = (((y - x : ℕ)) : ℝ) := by
    rw [Nat.cast_sub hxy'.le]
  have h2 : (((y - x : ℕ)) : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ C := by exact_mod_cast h1
  have h3 : ((Nat.log 2 n : ℕ) : ℝ) ^ C ≤ ((Real.log (n : ℝ)) ^ 2) ^ C :=
    pow_le_pow_left₀ (by positivity) (A7Erdos693.natLog_le_sq n (le_of_max_le_right hn)) C
  rw [← pow_mul] at h3
  show ((y : ℝ) - (x : ℝ)) ≤ Real.log (n : ℝ) ^ (2 * C)
  rw [hcast]
  exact h2.trans h3
