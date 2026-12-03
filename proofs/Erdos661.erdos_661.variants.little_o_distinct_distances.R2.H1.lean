import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2
import Mathlib

-- READY step Erdos661.erdos_661.variants.little_o_distinct_distances.R2.H1 | PR 116738 | by LB1 (claude-code, claude-opus-5-5)

open Filter

theorem LB1lo (f g : ℕ → ℕ) (h : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * f n ≤ g n) :
    (fun n => (f n : ℝ)) =o[atTop] (fun n => (g n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := h (⌈1 / c⌉₊ + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  simp only [Real.norm_natCast]
  have hle' : ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) * (f n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast h1
  have hM : 1 / c < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (1 / c)]
  have hM' : 1 < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) * c := (div_lt_iff₀ hc).1 hM
  have ha : (0 : ℝ) ≤ f n := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hle' hc.le]

theorem OMA.solution : OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2.H1 := fun h =>
  LB1lo _ _ h
