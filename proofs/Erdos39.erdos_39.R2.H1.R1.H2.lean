import OMAReductions.R_Erdos39_erdos_39_R2_H1_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos39.erdos_39.R2.H1.R1.H2`

For any `r ≥ 1`, `n ^ (2 * r) / 2 ^ n → 0` as `n → ∞` by `tendsto_pow_const_div_const_pow_of_one_lt`,
so eventually `(j + 2) ^ (2 * r) / 2 ^ (j + 2) < 1 / 4`. Clearing denominators gives
`((j + 2) ^ 2) ^ r = (j + 2) ^ (2 * r) ≤ 2 ^ j`.
-/

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R2_H1_R1.H2 := by
  intro r _
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * r) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (2 * r) (by norm_num : (1 : ℝ) < 2)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (2 * r) / (2 : ℝ) ^ n < 1 / 4 :=
    ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hev
  refine ⟨J, fun j hj => ?_⟩
  have h1 : ((j + 2 : ℕ) : ℝ) ^ (2 * r) / (2 : ℝ) ^ (j + 2) < 1 / 4 := hJ (j + 2) (by omega)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (j + 2) := by positivity
  have h2 : ((j + 2 : ℕ) : ℝ) ^ (2 * r) < (2 : ℝ) ^ j := by
    have hmul := (div_lt_iff₀ hpos).mp h1
    have hpow : (1 / 4 : ℝ) * (2 : ℝ) ^ (j + 2) = (2 : ℝ) ^ j := by
      rw [pow_add]
      ring
    linarith
  have h3 : (j + 2) ^ (2 * r) ≤ 2 ^ j := by
    exact_mod_cast h2.le
  rw [← pow_mul]
  exact h3
