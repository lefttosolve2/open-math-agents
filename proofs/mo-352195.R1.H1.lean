import OMAReductions.R_mo_352195_R1
import Mathlib

/-!
# Proof of `mo-352195.R1.H1`

Bridge: `(k+1) |2 c(N) - N| < 2N` gives `|c(N)/N - 1/2| < 1/(k+1)`, so `c(N)/N → 1/2`.
-/

namespace MO352195Bridge

lemma bridge (c : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ((k : ℤ) + 1) * |2 * ((c N : ℕ) : ℤ) - 1 * N| < 2 * N) :
    Filter.Tendsto (fun N : ℕ => ((c N : ℕ) : ℝ) / N) Filter.atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
  have hz := hN₀ N (le_of_max_le_left hN)
  have hr : ((k:ℝ) + 1) * |2 * (c N : ℝ) - N| < 2 * N := by
    have := (Int.cast_lt (R := ℝ)).mpr hz
    push_cast at this
    simpa using this
  rw [Real.dist_eq]
  have hNpos : (0:ℝ) < N := by linarith
  have e : (c N : ℝ) / N - 1/2 = (2 * (c N : ℝ) - N) / (2 * N) := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * N), div_lt_iff₀ (by positivity)]
  have hk1 : (0:ℝ) < k + 1 := by positivity
  have h3 : |2 * (c N:ℝ) - N| < 2 * N / (k+1) := by rw [lt_div_iff₀ hk1]; linarith
  have h4 : 2 * (N:ℝ) / (k+1) = 1/(k+1) * (2*N) := by ring
  rw [h4] at h3
  exact h3.trans (mul_lt_mul_of_pos_right hk (by positivity))

end MO352195Bridge

theorem OMA.solution : OMA.R_mo_352195_R1.H1 := fun h =>
  MO352195Bridge.bridge (fun N => (OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard) h
