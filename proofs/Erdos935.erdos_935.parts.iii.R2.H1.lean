import OMAReductions.R_Erdos935_erdos_935_parts_iii_R2
import Mathlib

/-!
# Proof of `Erdos935.erdos_935.parts.iii.R2.H1`

Bridge: if for every `M` eventually `M · b(n) ≤ n^(ℓ+1)`, then `0 ≤ b(n) / n^(ℓ+1) ≤ 1/M` eventually,
so the ratio tends to `0`.
-/

namespace E935Bridge

lemma bridge (b : ℕ → ℕ) (e : ℕ)
    (h : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * b n ≤ n ^ e) :
    Filter.Tendsto (fun n : ℕ ↦ ((b n : ℕ) : ℝ) / (n : ℝ) ^ e) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h (k + 1)
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hpos : (0:ℝ) < (n:ℝ) ^ e := by positivity
  have hR : ((k:ℝ) + 1) * (b n : ℝ) ≤ (n:ℝ) ^ e := by exact_mod_cast h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hpos]
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hb : (b n : ℝ) ≤ (n:ℝ) ^ e / ((k:ℝ) + 1) := by
    rw [le_div_iff₀ hk1]; linarith
  calc (b n : ℝ) ≤ (n:ℝ) ^ e / ((k:ℝ) + 1) := hb
    _ = 1 / ((k:ℝ) + 1) * (n:ℝ) ^ e := by ring
    _ < ε * (n:ℝ) ^ e := mul_lt_mul_of_pos_right hk hpos

end E935Bridge

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R2.H1 := by
  intro h ℓ hℓ
  exact E935Bridge.bridge (fun n => Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m)) (ℓ + 1) (h ℓ hℓ)
