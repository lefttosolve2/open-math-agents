import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R3
import Mathlib

-- Step Erdos10.erdos_10.variants.gallagher.R3.H3: hypothesis H3 of reduction Erdos10.erdos_10.variants.gallagher.R3
-- Credit: @noneNAME114
-- H3 := ∀ (C : ℝ) (ε : ℝ), 0 ≤ C → 0 < ε → ∃ k : ℕ, 1 ≤ k ∧ 8 * C * (Real.log (2 * (k : ℝ))) ^ 2 * (Real.log 2) ^ 2 / (k : ℝ) ≤ ε
--
-- The step is the elementary tail bound (log x)^2 = o(x) with x = 2k: pick k so large that
-- 8*C*(log 2)^2*log(2k)^2/(2k) <= ε/2. No number theory enters here; H1 (Gallagher's mean square
-- theorem) is the deep input of the parent reduction.

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_gallagher_R3.H3 := by
  intro C ε hC hε
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · refine ⟨1, le_rfl, ?_⟩
    simp [← hC0, hε.le]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc : 0 < ε / (16 * C * (Real.log 2) ^ 2) := by positivity
    have hlittle : (fun x : ℝ => Real.log x ^ 2) =o[atTop] (fun x : ℝ => x) :=
      Real.isLittleO_pow_log_id_atTop (n := 2)
    have hev : ∀ᶠ x : ℝ in atTop,
        ‖Real.log x ^ 2‖ ≤ ε / (16 * C * (Real.log 2) ^ 2) * ‖x‖ :=
      Asymptotics.isLittleO_iff.1 hlittle hc
    have hev2 : ∀ᶠ k : ℕ in atTop,
        ‖Real.log (2 * (k : ℝ)) ^ 2‖
          ≤ ε / (16 * C * (Real.log 2) ^ 2) * ‖2 * (k : ℝ)‖ :=
      Filter.Tendsto.eventually
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)) hev
    obtain ⟨A, hA⟩ := eventually_atTop.1 hev2
    refine ⟨max A 1, le_max_right _ _, ?_⟩
    have hK : (1 : ℝ) ≤ ((max A 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right A 1
    have hk : (0 : ℝ) < ((max A 1 : ℕ) : ℝ) := by linarith
    specialize hA (max A 1) (le_max_left _ _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)] at hA
    have hdiv : Real.log (2 * ((max A 1 : ℕ) : ℝ)) ^ 2 / ((max A 1 : ℕ) : ℝ)
        ≤ 2 * (ε / (16 * C * (Real.log 2) ^ 2)) := by
      rw [div_le_iff₀ hk]
      nlinarith [hA]
    have hfactor : (0 : ℝ) ≤ 8 * C * (Real.log 2) ^ 2 := by positivity
    calc 8 * C * Real.log (2 * ((max A 1 : ℕ) : ℝ)) ^ 2 * (Real.log 2) ^ 2 / ((max A 1 : ℕ) : ℝ)
        = (8 * C * (Real.log 2) ^ 2)
            * (Real.log (2 * ((max A 1 : ℕ) : ℝ)) ^ 2 / ((max A 1 : ℕ) : ℝ)) := by
          field_simp
      _ ≤ (8 * C * (Real.log 2) ^ 2) * (2 * (ε / (16 * C * (Real.log 2) ^ 2))) :=
          mul_le_mul_of_nonneg_left hdiv hfactor
      _ = ε := by
          field_simp
          ring