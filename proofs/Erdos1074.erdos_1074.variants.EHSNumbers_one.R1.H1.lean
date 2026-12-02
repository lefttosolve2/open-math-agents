import OMAReductions.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1.H1 := by
  intro h2
  have e : ∀ b : ℕ, Erdos1074.EHSNumbers.partialDensity Set.univ b =
      ((Erdos1074.EHSNumbers ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := by
    intro b
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  have ef : (fun b : ℕ => Erdos1074.EHSNumbers.partialDensity Set.univ b) =
      fun b : ℕ => ((Erdos1074.EHSNumbers ∩ Set.Iio b).ncard : ℝ) / (b : ℝ) := funext e
  show Tendsto (fun b : ℕ => Erdos1074.EHSNumbers.partialDensity Set.univ b) atTop (𝓝 1)
  rw [ef, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN⟩ := h2 (k + 1)
  refine ⟨max N₀ 1, fun N hN1 => ?_⟩
  have hc : (Erdos1074.EHSNumbers ∩ Set.Iio N).ncard ≤ N := by
    have := Set.ncard_le_ncard (Set.inter_subset_right (s := Erdos1074.EHSNumbers)) (Set.finite_Iio N)
    rwa [Set.ncard_Iio_nat] at this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hR : ((k : ℝ) + 1) * (N : ℝ) ≤ ((k : ℝ) + 1) * ((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℝ) + (N : ℝ) := by
    exact_mod_cast hN N (le_of_max_le_left hN1)
  have hcR : ((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℝ) ≤ (N : ℝ) := by exact_mod_cast hc
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one hNpos]; exact hcR)]
  have hle : 1 - ((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
    rw [one_sub_div hNpos.ne', div_le_div_iff₀ hNpos (by positivity)]
    linarith
  linarith
