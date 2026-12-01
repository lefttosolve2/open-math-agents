import OMAReductions.R_Erdos1137_erdos_1137_R2
import Mathlib

/-!
# Proof of `Erdos1137.erdos_1137.R2.H1`

Bridge: if for every `M` eventually `M · P(x) ≤ G(x)²`, then `0 ≤ P(x) / G(x)² ≤ 1/M` eventually
(the ratio is `0` when `G(x) = 0`, since then `P(x) = 0`), so the ratio tends to `0`.
-/

namespace E1137Bridge

lemma bridge (b c : ℕ → ℕ) (h : ∀ M : ℕ, ∃ N : ℕ, ∀ x ≥ N, M * b x ≤ c x) :
    Filter.Tendsto (fun x : ℕ ↦ ((b x : ℕ) : ℝ) / ((c x : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h (k + 1)
  refine ⟨N, fun x hx => ?_⟩
  have h1 := hN x hx
  rw [Real.dist_eq, sub_zero]
  rcases Nat.eq_zero_or_pos (c x) with hc | hc
  · have hb : b x = 0 := by
      rw [hc] at h1
      have := Nat.eq_zero_of_le_zero h1
      rcases Nat.mul_eq_zero.mp this with h' | h'
      · omega
      · exact h'
    simp [hb, hε]
  · have hpos : (0:ℝ) < (c x : ℝ) := by exact_mod_cast hc
    have hR : ((k:ℝ) + 1) * (b x : ℝ) ≤ (c x : ℝ) := by exact_mod_cast h1
    rw [abs_of_nonneg (by positivity), div_lt_iff₀ hpos]
    have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
    have hb : (b x : ℝ) ≤ (c x : ℝ) / ((k:ℝ) + 1) := by
      rw [le_div_iff₀ hk1]; linarith
    calc (b x : ℝ) ≤ (c x : ℝ) / ((k:ℝ) + 1) := hb
      _ = 1 / ((k:ℝ) + 1) * (c x : ℝ) := by ring
      _ < ε * (c x : ℝ) := mul_lt_mul_of_pos_right hk hpos

end E1137Bridge

open Filter Finset in
theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R2.H1 := by
  intro h
  have key := E1137Bridge.bridge
    (fun x => (range x).sup (fun n ↦ (primeGap n) * (primeGap (n - 1))))
    (fun x => ((range x).sup primeGap) ^ 2) h
  refine key.congr (fun x => ?_)
  push_cast
  rfl
