import OMAStatements.S_mse_574887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_574887.main := by
  rintro z hz ⟨L, hL⟩
  have h1 : Filter.Tendsto (fun n : ℕ => z ^ (n + 1)) Filter.atTop (nhds L) :=
    hL.comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun n : ℕ => z ^ (n + 1)) Filter.atTop (nhds (z * L)) :=
    (hL.const_mul z).congr (fun n => by ring)
  have h3 : L = z * L := tendsto_nhds_unique h1 h2
  have h4 : 1 = ‖L‖ := by
    have h5 := hL.norm
    simp only [norm_pow, hz, one_pow] at h5
    exact tendsto_nhds_unique tendsto_const_nhds h5
  have hL0 : L ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h4
    norm_num at h4
  have h6 : (z - 1) * L = 0 := by linear_combination -h3
  rcases mul_eq_zero.mp h6 with h7 | h7
  · linear_combination h7
  · exact absurd h7 hL0
