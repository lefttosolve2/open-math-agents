import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R2
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_parts_i_R2.H1 := by
  intro h2
  have e : ∀ b : ℕ, Erdos1074.EHSNumbers.partialDensity Set.univ b =
      ((Erdos1074.EHSNumbers ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := by
    intro b
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  have ef : (fun b : ℕ => Erdos1074.EHSNumbers.partialDensity Set.univ b) =
      fun b : ℕ => ((Erdos1074.EHSNumbers ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := funext e
  have hc : CauchySeq (fun b : ℕ => ((Erdos1074.EHSNumbers ∩ Set.Iio b).ncard : ℝ) / (b : ℝ)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN0, hN⟩ := h2 (k + 1) (Nat.succ_pos k)
    refine ⟨N, fun n hn => ?_⟩
    have hd := hN n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
    have hdR : ((k : ℝ) + 1) * |((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℝ) * (n : ℝ) - ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℝ) * (N : ℝ)| ≤ (N : ℝ) * (n : ℝ) := by
      have := (Int.cast_le (R := ℝ)).mpr hd
      push_cast at this
      exact this
    rw [Real.dist_eq, div_sub_div _ _ hnR.ne' hNR.ne', abs_div, abs_of_pos (mul_pos hnR hNR)]
    have hsw : |((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℝ) * (N : ℝ) - (n : ℝ) * ((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℝ)| =
        |((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℝ) * (n : ℝ) - ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℝ) * (N : ℝ)| := by
      rw [abs_sub_comm]
      ring_nf
    rw [hsw]
    calc |((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℝ) * (n : ℝ) - ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℝ) * (N : ℝ)| / ((n : ℝ) * (N : ℝ))
        ≤ 1 / ((k : ℝ) + 1) := by
          rw [div_le_div_iff₀ (mul_pos hnR hNR) (by positivity)]
          linarith
      _ < ε := hk
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, ?_⟩
  show Tendsto (fun b : ℕ => Erdos1074.EHSNumbers.partialDensity Set.univ b) atTop (𝓝 L)
  rw [ef]
  exact hL
