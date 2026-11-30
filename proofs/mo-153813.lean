import OMAStatements.S_mo_153813
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_153813.main := by
  intro n f hf hP c q hc hc_top hq A hA hqA
  set Astar : Set (EuclideanSpace ℝ (Fin n)) := {x | c ≤ f x}
  have hAstar : MeasurableSet Astar := measurableSet_le measurable_const hf
  set P := volume.withDensity f
  have hP_inter_ne_top : P (Astar ∩ A) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [hP.measure_univ]) (measure_mono (Set.subset_univ _))
  have hP_diff_le : P (Astar \ A) ≤ P (A \ Astar) := by
    have h1 : P (Astar \ A) + P (Astar ∩ A) = P Astar :=
      measure_sdiff_add_inter Astar hA
    have h2 : P (A \ Astar) + P (Astar ∩ A) = P A := by
      rw [Set.inter_comm]
      exact measure_sdiff_add_inter A hAstar
    have hle : P (Astar \ A) + P (Astar ∩ A) ≤ P (A \ Astar) + P (Astar ∩ A) := by
      rw [h1, h2, hq]
      exact hqA
    exact (ENNReal.add_le_add_iff_right hP_inter_ne_top).mp hle
  have h_low : c * volume (Astar \ A) ≤ P (Astar \ A) := by
    rw [withDensity_apply f (hAstar.diff hA)]
    calc
      c * volume (Astar \ A) = ∫⁻ _ in Astar \ A, c ∂volume := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Astar \ A, f x ∂volume :=
        setLIntegral_mono' (hAstar.diff hA) fun x hx => hx.1
  have h_high : P (A \ Astar) ≤ c * volume (A \ Astar) := by
    rw [withDensity_apply f (hA.diff hAstar)]
    calc
      ∫⁻ x in A \ Astar, f x ∂volume ≤ ∫⁻ _ in A \ Astar, c ∂volume :=
        setLIntegral_mono' (hA.diff hAstar) fun x hx => le_of_not_ge hx.2
      _ = c * volume (A \ Astar) := by rw [setLIntegral_const]
  have h_mul : c * volume (Astar \ A) ≤ c * volume (A \ Astar) :=
    h_low.trans (hP_diff_le.trans h_high)
  have h_vol_diff : volume (Astar \ A) ≤ volume (A \ Astar) := by
    have hinv := mul_le_mul_right h_mul c⁻¹
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc.ne' hc_top, one_mul, one_mul] at hinv
  calc
    volume Astar = volume (Astar \ A) + volume (Astar ∩ A) :=
      (measure_sdiff_add_inter Astar hA).symm
    _ ≤ volume (A \ Astar) + volume (Astar ∩ A) := by gcongr
    _ = volume A := by
      rw [Set.inter_comm]
      exact measure_sdiff_add_inter A hAstar
