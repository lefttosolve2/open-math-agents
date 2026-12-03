import OMAReductions.R_Erdos86_erdos_86_R3
import Mathlib

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R3.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h (m + 1) (Nat.succ_pos m)
  rw [eventually_atTop]
  refine ⟨N, fun n hn H hH hE => hN n hn H hH ?_⟩
  set k : ℝ := (m : ℝ) + 1 with hk
  have hk0 : (0 : ℝ) < k := by positivity
  have hkε : 1 < k * ε := by
    have := (div_lt_iff₀ hk0).mp hm
    linarith
  set X : ℝ := (n : ℝ) * 2 ^ (n - 1 : ℕ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hE' : (1 / 2 + ε) * X ≤ (H.edgeSet.ncard : ℝ) := by rw [hX, ← mul_assoc]; exact hE
  have h2 : 2 * k * ((1 / 2 + ε) * X) ≤ 2 * k * (H.edgeSet.ncard : ℝ) :=
    mul_le_mul_of_nonneg_left hE' (by positivity)
  have h3 : 1 * X ≤ (k * ε) * X := mul_le_mul_of_nonneg_right hkε.le hX0
  have hreal : (k + 2) * X ≤ 2 * k * (H.edgeSet.ncard : ℝ) := by nlinarith
  have hcast : ((((m + 1) + 2) * n * 2 ^ (n - 1) : ℕ) : ℝ) ≤ ((2 * (m + 1) * H.edgeSet.ncard : ℕ) : ℝ) := by
    push_cast
    have : ((m : ℝ) + 1 + 2) * n * 2 ^ (n - 1) = (k + 2) * X := by rw [hk, hX]; ring
    rw [this]
    linarith
  exact_mod_cast hcast
