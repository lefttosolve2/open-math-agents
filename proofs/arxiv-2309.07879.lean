import OMAStatements.S_arxiv_2309_07879
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2309.07879`: Rate monotonicity of the Silver Stepsize Schedule

We first show by induction that `silver κ i ∈ (0, 1]` for all `κ ≥ 1` and `i : ℕ`.
With `s := √(1 + (1 - z) ^ 2)`, the upper bound `nextSilver z ≤ 1` follows from the polynomial
identity `(1 - z * (1 - z)) ^ 2 - z ^ 2 * (1 + (1 - z) ^ 2) = (1 - z) ^ 2 ≥ 0`.

For the rate step `rate κ (i + 1) ≤ (rate κ i) ^ 2`, both sides are squares of nonnegative numbers
in `[0, 1]`, so it suffices to show `(1 - nextSilver z) / (1 + nextSilver z) ≤ ((1 - z) / (1 + z)) ^ 2`.
Cross-multiplying reduces this to `2 ≤ (1 - z + s) * (1 + z ^ 2)`, which follows from the exact
quartic identity `(1 + (1 - z) ^ 2) * (1 + z ^ 2) ^ 2 - (1 + z - z ^ 2 + z ^ 3) ^ 2 = (1 - z) ^ 4 ≥ 0`.
-/

namespace OMA.S_arxiv_2309_07879.ProofAux

open OMA.S_arxiv_2309_07879 (nextSilver silver rate)

private lemma nextSilver_mem_Ioc {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 < nextSilver z ∧ nextSilver z ≤ 1 := by
  unfold nextSilver
  set s := Real.sqrt (1 + (1 - z) ^ 2)
  have hs_ge : 1 ≤ s := by
    have h1 : (1 : ℝ) ≤ 1 + (1 - z) ^ 2 := by linarith [sq_nonneg (1 - z)]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ s := Real.sqrt_le_sqrt h1
  have hs_sq : s ^ 2 = 1 + (1 - z) ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · exact mul_pos hz0 (by linarith)
  · have h_rhs_nonneg : 0 ≤ 1 - z * (1 - z) := by
      have hid : 1 - z * (1 - z) = (z - 1 / 2) ^ 2 + 3 / 4 := by ring
      linarith [sq_nonneg (z - 1 / 2)]
    have h_sq : (z * s) ^ 2 ≤ (1 - z * (1 - z)) ^ 2 := by
      have hdiff : (1 - z * (1 - z)) ^ 2 - (z * s) ^ 2 = (1 - z) ^ 2 := by
        calc (1 - z * (1 - z)) ^ 2 - (z * s) ^ 2
            = (1 - z * (1 - z)) ^ 2 - z ^ 2 * s ^ 2 := by ring
          _ = (1 - z * (1 - z)) ^ 2 - z ^ 2 * (1 + (1 - z) ^ 2) := by rw [hs_sq]
          _ = (1 - z) ^ 2 := by ring
      have hsq_nn : 0 ≤ (1 - z) ^ 2 := sq_nonneg (1 - z)
      linarith
    have hzs : z * s ≤ 1 - z * (1 - z) := le_of_sq_le_sq h_sq h_rhs_nonneg
    have hexp : z * (1 - z + s) = z * (1 - z) + z * s := by ring
    linarith

private lemma silver_mem_Ioc {κ : ℝ} (hκ : 1 ≤ κ) (i : ℕ) :
    0 < silver κ i ∧ silver κ i ≤ 1 := by
  induction i with
  | zero =>
    have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
    refine ⟨div_pos zero_lt_one hκpos, ?_⟩
    rw [silver, div_le_one hκpos]
    exact hκ
  | succ i ih =>
    exact nextSilver_mem_Ioc ih.1 ih.2

private lemma rate_step {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    ((1 - nextSilver z) / (1 + nextSilver z)) ^ 2 ≤ (((1 - z) / (1 + z)) ^ 2) ^ 2 := by
  set z' := nextSilver z
  have ⟨hz'0, hz'1⟩ : 0 < z' ∧ z' ≤ 1 := nextSilver_mem_Ioc hz0 hz1
  set s := Real.sqrt (1 + (1 - z) ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 + (1 - z) ^ 2 := Real.sq_sqrt (by positivity)
  have hkey : 2 ≤ (1 - z + s) * (1 + z ^ 2) := by
    have h_lhs_sq : (1 + z - z ^ 2 + z ^ 3) ^ 2 ≤ (s * (1 + z ^ 2)) ^ 2 := by
      have hdiff : (s * (1 + z ^ 2)) ^ 2 - (1 + z - z ^ 2 + z ^ 3) ^ 2 = (1 - z) ^ 4 := by
        calc (s * (1 + z ^ 2)) ^ 2 - (1 + z - z ^ 2 + z ^ 3) ^ 2
            = s ^ 2 * (1 + z ^ 2) ^ 2 - (1 + z - z ^ 2 + z ^ 3) ^ 2 := by ring
          _ = (1 + (1 - z) ^ 2) * (1 + z ^ 2) ^ 2 - (1 + z - z ^ 2 + z ^ 3) ^ 2 := by rw [hs_sq]
          _ = (1 - z) ^ 4 := by ring
      have h4 : 0 ≤ (1 - z) ^ 4 := by positivity
      linarith
    have h_s_nonneg : 0 ≤ s * (1 + z ^ 2) := by positivity
    have hlin : 1 + z - z ^ 2 + z ^ 3 ≤ s * (1 + z ^ 2) :=
      le_of_sq_le_sq h_lhs_sq h_s_nonneg
    have hexpand : (1 - z + s) * (1 + z ^ 2) - 2 =
        s * (1 + z ^ 2) - (1 + z - z ^ 2 + z ^ 3) := by ring
    linarith
  have hmul : 2 * z ≤ z' * (1 + z ^ 2) := by
    have hz'_eq : z' = z * (1 - z + s) := rfl
    rw [hz'_eq, mul_assoc, mul_comm (2 : ℝ) z]
    exact mul_le_mul_of_nonneg_left hkey hz0.le
  have hcross : (1 - z') * (1 + z) ^ 2 ≤ (1 + z') * (1 - z) ^ 2 := by
    have hid : (1 + z') * (1 - z) ^ 2 - (1 - z') * (1 + z) ^ 2 =
        2 * (z' * (1 + z ^ 2) - 2 * z) := by ring
    linarith
  have hfrac : (1 - z') / (1 + z') ≤ ((1 - z) / (1 + z)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by linarith : 0 < 1 + z')
      (sq_pos_of_pos (by linarith : 0 < 1 + z)), mul_comm ((1 - z) ^ 2)]
    exact hcross
  have hfrac_nonneg : 0 ≤ (1 - z') / (1 + z') := div_nonneg (by linarith) (by linarith)
  exact pow_le_pow_left₀ hfrac_nonneg hfrac 2

private lemma main_proof : ∀ (κ : ℝ), 1 ≤ κ → ∀ i : ℕ, rate κ (i + 1) ≤ (rate κ i) ^ 2 := by
  intro κ hκ i
  have hmem := silver_mem_Ioc hκ i
  exact rate_step hmem.1 hmem.2

end OMA.S_arxiv_2309_07879.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main :=
  OMA.S_arxiv_2309_07879.ProofAux.main_proof
