import OMAReductions.R_Erdos604_erdos_604_variants_average_R1_H2_R1

open Finset Erdos604 Filter
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1.H1 := by
  rintro ⟨K, N, hK, hN1, hN⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨Real.sqrt (K : ℝ), Real.sqrt_pos.mpr hK_pos, eventually_atTop.mpr ⟨N, fun n hn A hA => ?_⟩⟩
  dsimp only
  intro hlt1 hlt2
  set M := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
  have hn1 : 1 ≤ n := le_trans hN1 hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hsq_lt : (M : ℝ) ^ 2 * Real.log (n : ℝ) < (n : ℝ) ^ 2 := by
    have h1 : ((M : ℝ) * (Real.log (n : ℝ)).sqrt) ^ 2 < (n : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt2 (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt hlog_nonneg] at h1
    exact h1
  have hbound := hN n hn A hA hlt1 hsq_lt
  have hpow : (n : ℝ) ^ 2 ≤
      (Real.sqrt (K : ℝ) * (Real.log (n : ℝ)).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hK_pos), Real.sq_sqrt hlog_nonneg]
    exact hbound
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
