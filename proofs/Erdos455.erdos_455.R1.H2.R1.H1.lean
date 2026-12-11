import OMAReductions.R_Erdos455_erdos_455_R1_H2_R1
import Mathlib

open Filter

/-- If `m > 1 / ε` and `m * N ≤ c` over the naturals, then `N ≤ ε * c` over the reals. -/
theorem OMA.count_le_eps (ε : ℝ) (m N c : ℕ) (hε : 0 < ε) (hm : 1 / ε < m) (h : m * N ≤ c) :
    (N : ℝ) ≤ ε * c := by
  have h' : (m : ℝ) * N ≤ c := by exact_mod_cast h
  have hεm : 1 ≤ ε * m := by
    have := (div_lt_iff₀ hε).mp hm
    linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hc : ε * ((m : ℝ) * N) ≤ ε * c := mul_le_mul_of_nonneg_left h' hε.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hεm) hN]

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R1_H2_R1.H1 := by
  intro h q hq hp ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : (0 : ℝ) < m := lt_trans (one_div_pos.mpr hε) hm
  obtain ⟨D₀, hD⟩ := h q hq hp m (Nat.succ_le_of_lt (by exact_mod_cast hm0))
  rw [eventually_atTop]
  exact ⟨D₀, fun D hDD M => OMA.count_le_eps ε m _ D hε hm (hD D hDD M)⟩
