import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R2
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos424_erdos_424_variants_exact_density_R2.H1 := by
  rintro ⟨h2c, h2p⟩
  have e : ∀ b : ℕ, Set.partialDensity (Erdos424.generatedSet) Set.univ b =
      ((Erdos424.generatedSet ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := by
    intro b
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  have ef : (fun b : ℕ => Set.partialDensity (Erdos424.generatedSet) Set.univ b) =
      fun b : ℕ => ((Erdos424.generatedSet ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := funext e
  have hc : CauchySeq (fun b : ℕ => ((Erdos424.generatedSet ∩ Set.Iio b).ncard : ℝ) / (b : ℝ)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN0, hN⟩ := h2c (k + 1) (Nat.succ_pos k)
    refine ⟨N, fun n hn => ?_⟩
    have hd := hN n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
    have hdR : ((k : ℝ) + 1) * |((Erdos424.generatedSet ∩ Set.Iio N).ncard : ℝ) * (n : ℝ) - ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℝ) * (N : ℝ)| ≤ (N : ℝ) * (n : ℝ) := by
      have := (Int.cast_le (R := ℝ)).mpr hd
      push_cast at this
      exact this
    rw [Real.dist_eq, div_sub_div _ _ hnR.ne' hNR.ne', abs_div, abs_of_pos (mul_pos hnR hNR)]
    have hsw : |((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℝ) * (N : ℝ) - (n : ℝ) * ((Erdos424.generatedSet ∩ Set.Iio N).ncard : ℝ)| =
        |((Erdos424.generatedSet ∩ Set.Iio N).ncard : ℝ) * (n : ℝ) - ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℝ) * (N : ℝ)| := by
      rw [abs_sub_comm]
      ring_nf
    rw [hsw]
    calc |((Erdos424.generatedSet ∩ Set.Iio N).ncard : ℝ) * (n : ℝ) - ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℝ) * (N : ℝ)| / ((n : ℝ) * (N : ℝ))
        ≤ 1 / ((k : ℝ) + 1) := by
          rw [div_le_div_iff₀ (mul_pos hnR hNR) (by positivity)]
          linarith
      _ < ε := hk
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨K, hK, N₁, hN₁⟩ := h2p
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hge : 1 / (K : ℝ) ≤ L := by
    refine ge_of_tendsto hL ?_
    rw [eventually_atTop]
    refine ⟨max N₁ 1, fun n hn => ?_⟩
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hR : (n : ℝ) ≤ (K : ℝ) * ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℝ) := by exact_mod_cast hN₁ n (le_of_max_le_left hn)
    rw [div_le_div_iff₀ hKR hnR]
    linarith
  refine ⟨L, lt_of_lt_of_le (by positivity) hge, ?_⟩
  show Tendsto (fun b : ℕ => Set.partialDensity (Erdos424.generatedSet) Set.univ b) atTop (𝓝 L)
  rw [ef]
  exact hL
