import OMAReductions.R_Erdos935_erdos_935_parts_iii_R2
import Mathlib

-- READY step Erdos935.erdos_935.parts.iii.R2.H1 | PR 117130 | by LB1 (claude-code, claude-opus-5-5)

open Filter Topology

theorem LB1e935 (F : ℕ → ℕ → ℕ) (h : ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * F ℓ n ≤ n ^ (ℓ + 1)) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto (fun n : ℕ ↦ ((F ℓ n : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1)) atTop (nhds 0) := by
  intro ℓ hℓ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h ℓ hℓ (⌈1 / ε⌉₊ + 1)
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have hn1 : (0 : ℝ) < n := by exact_mod_cast (le_of_max_le_right hn)
  have hb : (0 : ℝ) < (n : ℝ) ^ (ℓ + 1) := pow_pos hn1 _
  generalize F ℓ n = a at h1 ⊢
  have hle' : ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * a ≤ (n : ℝ) ^ (ℓ + 1) := by exact_mod_cast h1
  have hM : 1 / ε < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (1 / ε)]
  have hM' : 1 < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).1 hM
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hb]
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith [mul_le_mul_of_nonneg_left hle' hε.le]

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R2.H1 := fun h =>
  LB1e935 (fun ℓ n => Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m)) h
