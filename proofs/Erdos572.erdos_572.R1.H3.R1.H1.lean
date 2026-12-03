import OMAReductions.R_Erdos572_erdos_572_R1_H3_R1
import Mathlib

/-!
# Step `Erdos572.erdos_572.R1.H3.R1.H1`

From `n ^ (k+1) ≤ C E ^ k` take `k`-th roots: with `c = (1/C) ^ (1/k) > 0`,
`c n ^ (1 + 1/k) = (n ^ (k+1) / C) ^ (1/k) ≤ (E ^ k) ^ (1/k) = E`.
-/

namespace OMAStepErdos572H1

theorem root_le (n E C k : ℕ) (hk : 1 ≤ k) (hC : 1 ≤ C) (h : n ^ (k + 1) ≤ C * E ^ k) :
    ((1 / (C : ℝ)) ^ ((1 : ℝ) / k)) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (E : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hE : (E : ℝ) = ((E : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hk0,
      Real.rpow_one]
  have hn : (n : ℝ) ^ (1 + 1 / (k : ℝ)) = ((n : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  rw [hE, hn, mul_comm, ← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  have h' : ((n : ℝ) ^ (k + 1)) ≤ (C : ℝ) * (E : ℝ) ^ k := by exact_mod_cast h
  rw [mul_one_div, div_le_iff₀ hC0]
  linarith

end OMAStepErdos572H1

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R1_H3_R1.H1 := by
  intro h k hk
  obtain ⟨C, N, hC, hN⟩ := h k hk
  have hk1 : 1 ≤ k := by omega
  refine ⟨(1 / (C : ℝ)) ^ ((1 : ℝ) / k), by
    have : (0 : ℝ) < 1 / (C : ℝ) := by
      have : (0 : ℝ) < C := by exact_mod_cast hC
      positivity
    positivity, Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  exact OMAStepErdos572H1.root_le n _ C k hk1 hC (hN n hn)
